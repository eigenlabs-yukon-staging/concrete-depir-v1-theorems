#!/usr/bin/env python3
"""Exact cost script and circuit verifier for Shared-Ball Multi-Group Finite-Difference PIR.

Generalizes the multi-group shared-Hamming-ball XOR-cancellation construction (Yukon Complexity v2
#171, 9ffa9232-550f-4e94-813c-fcbe73faaa0d) to arbitrary odd degree D = 2s + 1, dimension m >= 2D+2,
power-of-two group count G = 2^g (g >= 1), and aligned 4 KiB record width k = 2^a * 32768 (a >= 0).

Standard library only; exact integers throughout; deterministic.
"""
from itertools import combinations
import json
import math
import os
import random
import sys

W_BLOCK = 32768
ZERO, ONE = -1, -2


class Circuit:
    """Minimal fan-in-2 Boolean circuit DAG matching the challenge's reference_circuits.py."""
    def __init__(self):
        self.nodes = []
        self.memo = {}
        self.inputs = []

    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        nd = self.nodes[a]
        if nd[0] == "not":
            return nd[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0b1100:
            return a
        if table == 0b0011:
            return self.NOT(a)
        if table == 0b1010:
            return b
        if table == 0b0101:
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b):  return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def size(self, outputs):
        seen = set()
        stk = [o for o in outputs if o >= 0]
        while stk:
            u = stk.pop()
            if u in seen:
                continue
            seen.add(u)
            nd = self.nodes[u]
            if nd[0] == "not":
                if nd[1] >= 0:
                    stk.append(nd[1])
            elif nd[0] == "g":
                if nd[2] >= 0:
                    stk.append(nd[2])
                if nd[3] >= 0:
                    stk.append(nd[3])
        return sum(1 for u in seen if self.nodes[u][0] != "in")


def V(m, r):
    return sum(math.comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def Z(m, D):
    """Exact gate count of the m-stage subset zeta transform from weight layer D."""
    return sum(
        math.comb(m - p - 1, t - 1) * ((1 << p) - V(p, D - t))
        for p in range(m)
        for t in range(1, min(D, m - p) + 1)
    )


def dec_gates(g):
    """Exact gate count of the NOT-free 2^g-way binary tree decoder (0 for g=1, 2*2^g-4 for g>=2)."""
    return 0 if g == 1 else (2 * (1 << g) - 4)


def pairs(m,D):
    assert m >= 2*D+2 and D>=3 and D%2
    for j in [0,D+1]+[j for j in range(m) if j not in (0,D+1)]:
        yield tuple(sorted((j+i)%m for i in range(D)))
        yield tuple(sorted([j]+[(j-i)%m for i in range(2,D+1)]))


def labels(m,D):
    reserved = set(pairs(m,D))
    yield from pairs(m,D)
    for S in combinations(range(m),D):
        if S not in reserved:
            yield S


def certify_real_size(m,D):
    M=math.comb(m,D)
    P=list(pairs(m,D))
    assert len(set(P))==2*m and all(len(set(S))==D for S in P)
    assert {next(iter(set(P[i])&set(P[i+1]))) for i in range(0,2*m,2)}==set(range(m))
    assert all(len(set(P[i])&set(P[i+1]))==1 for i in range(0,2*m,2))
    assert all(sum(j in S for S in P[:4]) <= 2 for j in range(m))
    counts=[]
    for p in range((2*m-1).bit_length()):
        b=1<<p
        cnt=M//(2*b)*b+max(0,M%(2*b)-b)
        assert cnt>math.comb(m-1,D-1)
        counts.append(cnt)
    assert M-(1<<((M-1).bit_length()-1))>=2
    return dict(status="PASS",m=m,D=D,capacity=M,low_bit_counts=counts,
                support_limit=math.comb(m-1,D-1),gates=(D+2)*M-m-4)


def unrank_gates(m,D):
    return certify_real_size(m,D)['gates']


def build_unrank(c,inputs,m,D):
    M=math.comb(m,D)
    tags=[c.gate(t,*inputs[:2]) for t in (1,4,2,8)]
    for p,b in enumerate(inputs[2:],2):
        step=1<<p
        nxt=tags[:]
        for u in range(min(step,M-step)):
            nxt[u]=c.gate(4,tags[u],b)
            nxt.append(c.gate(8,tags[u],b))
        tags=nxt
    assert len(tags)==M
    rows=[[] for _ in range(m)]
    starts={}
    for r,S in enumerate(labels(m,D)):
        if r<2*m:
            if r%2==0:
                prev=set(S)
            else:
                j,=prev.intersection(S)
                starts[j]=(r-1,r)
        for j in S:
            rows[j].append(r)
    out=[]
    for j,row in enumerate(rows):
        a,b=starts[j]
        u=c.XOR(tags[a],tags[b])
        for r in row:
            if r!=a and r!=b:
                u=c.XOR(u,tags[r])
        out.append(u)
    return out


def native_points():
    res=[]
    for m,D,a,g in HEADLINE_PARAMS.values():
        pt,_=point_record(m,D,a,g)
        srv=dict(zip(('S','R','B','U','GA','GP','Cq','Ca'),map(int,pt['s1'])))
        res.append(dict(n0=int(pt['n0']),params=dict(m=m,D=D,a=a,g=g),
                        servers=[srv,dict(srv)],GQ=int(pt['gq']),GR=int(pt['gr']),
                        kc="perfect",kp="perfect"))
    return res


def nominations():
    return []


def build_decoder(c, g_bits):
    """Build NOT-free 2^g-way binary tree decoder for g >= 2 (exact 2*2^g - 4 gates)."""
    g = len(g_bits)
    assert g >= 2
    b0, b1 = g_bits[0], g_bits[1]
    cur = [
        c.gate(0b0001, b0, b1),
        c.gate(0b0100, b0, b1),
        c.gate(0b0010, b0, b1),
        c.gate(0b1000, b0, b1),
    ]
    for t in range(2, g):
        bt = g_bits[t]
        nxt = [None] * (2 * len(cur))
        for idx, p in enumerate(cur):
            nxt[idx] = c.gate(0b0100, p, bt)
            nxt[idx + len(cur)] = c.gate(0b1000, p, bt)
        cur = nxt
    return cur


def build_query(m, D, g, k):
    """Build exact client query circuit for (m, D, G=2^g, k=2^w_copy)."""
    G = 1 << g
    cap = math.comb(m, D)
    w_copy = (k - 1).bit_length()
    w_rank = (cap - 1).bit_length()
    c = Circuit()
    idx_wires = [c.input() for _ in range(w_copy + g + w_rank)]
    copy_wires = idx_wires[:w_copy]
    g_wires = idx_wires[w_copy:w_copy + g]
    rank_wires = idx_wires[w_copy + g:]
    coin_wires = [c.input() for _ in range(G * m)]

    E = build_unrank(c, rank_wires, m, D)
    q2 = []
    if g == 1:
        b0 = g_wires[0]
        for j in range(m):
            q2.append(c.XOR(coin_wires[j], c.gate(0b0010, b0, E[j])))
        for j in range(m):
            q2.append(c.XOR(coin_wires[m + j], c.AND(b0, E[j])))
    else:
        h = build_decoder(c, g_wires)
        for grp in range(G):
            hg = h[grp]
            base = grp * m
            for j in range(m):
                q2.append(c.XOR(coin_wires[base + j], c.AND(hg, E[j])))
    return c, idx_wires, coin_wires, q2, E, copy_wires


def build_preprocess_lane(m, D):
    """Build exact single-lane subset zeta transform circuit from C(m, D) inputs to 2^m outputs."""
    c = Circuit()
    cap = math.comb(m, D)
    db_w = [c.input() for _ in range(cap)]
    table = [ZERO] * (1 << m)
    for rnk,S in enumerate(labels(m,D)):
        table[sum(1 << j for j in S)] = db_w[rnk]
    for bit in range(m):
        step = 1 << bit
        for x in range(1 << m):
            if x & step:
                table[x] = c.XOR(table[x], table[x ^ step])
    return c, db_w, table


def build_answer_circuit(m, D, g, k):
    """Build exact server answer circuit (address NOTs + G-way XOR reduction across B(m, s) * k bits)."""
    G = 1 << g
    s = (D - 1) // 2
    B = V(m, s)
    c = Circuit()
    q_wires = [c.input() for _ in range(G * m)]
    # Shared NOTs for toggled read-address pins
    inv_q = [c.NOT(w) for w in q_wires]
    # Read block data inputs: G * B * k bits
    read_wires = [c.input() for _ in range(G * B * k)]
    ans = []
    for pos in range(B * k):
        acc = read_wires[pos]
        for grp in range(1, G):
            acc = c.XOR(acc, read_wires[grp * B * k + pos])
        ans.append(acc)
    return c, q_wires, inv_q, read_wires, ans


def build_reconstruct(m, D, k):
    """Build exact client reconstruction circuit."""
    s = (D - 1) // 2
    offsets = []
    for t in range(s + 1):
        offsets.extend(combinations(range(m), t))
    B = len(offsets)
    w_copy = (k - 1).bit_length()
    c = Circuit()
    E = [c.input() for _ in range(m)]
    copy_wires = [c.input() for _ in range(w_copy)]
    Y1 = [c.input() for _ in range(B * k)]
    Y2 = [c.input() for _ in range(B * k)]

    inE = {(): ONE}
    for j in range(m):
        inE[(j,)] = E[j]
    for A in offsets:
        if len(A) >= 2:
            inE[A] = c.AND(inE[A[:-1]], E[A[-1]])

    acc = [c.XOR(Y1[lane], Y2[lane]) for lane in range(k)]
    for oi in range(1, B):
        sel = inE[offsets[oi]]
        base = oi * k
        for lane in range(k):
            d = c.XOR(Y1[base + lane], Y2[base + lane])
            acc[lane] = c.XOR(acc[lane], c.AND(sel, d))

    cur = acc
    for bit_i in range(w_copy):
        sel = copy_wires[bit_i]
        cur = [c.MUX(sel, cur[idx], cur[idx + 1]) for idx in range(0, len(cur), 2)]
    assert len(cur) == 1
    return c, E, copy_wires, Y1, Y2, cur[0]


def eval_circuit(c, in_vals, outs):
    vals = []
    ii = 0
    for nd in c.nodes:
        if nd[0] == "in":
            vals.append(in_vals[ii]); ii += 1
        elif nd[0] == "not":
            a = vals[nd[1]] if nd[1] >= 0 else (0 if nd[1] == ZERO else 1)
            vals.append(1 - a)
        else:
            _, tbl, ai, bi = nd
            a = vals[ai] if ai >= 0 else (0 if ai == ZERO else 1)
            b = vals[bi] if bi >= 0 else (0 if bi == ZERO else 1)
            vals.append((tbl >> (2 * a + b)) & 1)
    return [vals[o] if o >= 0 else (0 if o == ZERO else 1) for o in outs]


def point_record(m, D, a, g):
    """Return exact cdp1 native point dict and converted (W, S, C, L, P) for pad conversion."""
    assert D >= 3 and D % 2 == 1 and m >= 2 * D and a >= 0 and g >= 1
    s = (D - 1) // 2
    B = V(m, s)
    f_str = 1 << a
    k = f_str * W_BLOCK
    G = 1 << g
    cap = math.comb(m, D)
    n0 = G * cap * k

    S = G * (1 << m) * k
    R = G * f_str * B
    U = W_BLOCK * R
    GA = G * m + (G - 1) * B * k
    GP = G * k * Z(m, D)
    Cq = G * m
    Ca = B * k
    ug = unrank_gates(m, D)
    GQ = ug + dec_gates(g) + 2 * G * m
    GR = (B - 1 - m) + (3 * B - 2) * k + 3 * (k - 1)

    W = W_BLOCK * R + GA
    C = Cq + Ca
    L = GQ + GR
    P = S + GP
    pid = f"sbfd_m{m}D{D}f{f_str}G2p{g}"
    s1 = [str(S), str(R), str(R), str(U), str(GA), str(GP), str(Cq), str(Ca)]
    pt = {
        "id": pid,
        "n0": str(n0),
        "s1": s1,
        "s2": s1,
        "gq": str(GQ),
        "gr": str(GR),
        "kc": "p",
        "kp": "p",
    }
    scores = {"W": str(W), "S": str(S), "C": str(C), "L": str(L), "P": str(P)}
    return pt, scores


def small_case_test():
    """Exhaustive end-to-end verification across every construction branch (g=1, g=2, g=3, D=3, D=5, k=2, k=4)."""
    cases = [(8,3,1,2),(8,3,2,4),(9,3,3,2),(12,5,1,2)]
    rng = random.Random(20270101)
    summary = []
    for m, D, g, k in cases:
        G = 1 << g
        s = (D - 1) // 2
        B = V(m, s)
        cap = math.comb(m, D)
        n0 = G * cap * k

        # 1. Preprocessing circuit gate count & functionality
        cp, db_w, tbl_w = build_preprocess_lane(m, D)
        gp_lane_built = cp.size(tbl_w)
        gp_lane_form = Z(m, D)
        assert gp_lane_built == gp_lane_form, f"GP mismatch ({m},{D}): {gp_lane_built} != {gp_lane_form}"

        # 2. Query circuit gate count
        cq, idx_w, coin_w, q2_w, E_w, copy_w = build_query(m, D, g, k)
        ug = unrank_gates(m, D)
        gq_built = cq.size(q2_w)
        gq_form = ug + dec_gates(g) + 2 * G * m
        assert gq_built == gq_form, f"GQ mismatch ({m},{D},{g},{k}): {gq_built} != {gq_form}"

        # 3. Server answer circuit gate count
        ca, q_in, inv_q, rd_w, ans_w = build_answer_circuit(m, D, g, k)
        ga_built = ca.size(inv_q + ans_w)
        ga_form = G * m + (G - 1) * B * k
        assert ga_built == ga_form, f"GA mismatch ({m},{D},{g},{k}): {ga_built} != {ga_form}"

        # 4. Reconstruct circuit gate count
        cr, Er, copy_r, Y1_r, Y2_r, out_r = build_reconstruct(m, D, k)
        gr_built = cr.size([out_r])
        gr_form = (B - 1 - m) + (3 * B - 2) * k + 3 * (k - 1)
        assert gr_built == gr_form, f"GR mismatch ({m},{D},{k}): {gr_built} != {gr_form}"

        # 5. End-to-end PIR correctness over ALL valid indices
        db = [rng.randint(0, 1) for _ in range(n0)]
        tables = [[[0] * k for _ in range(1 << m)] for _ in range(G)]
        for grp in range(G):
            for lane in range(k):
                lane_db = [db[((rnk * G) + grp) * k + lane] for rnk in range(cap)]
                t_vals = eval_circuit(cp, lane_db, tbl_w)
                for x in range(1 << m):
                    tables[grp][x][lane] = t_vals[x]

        offsets = []
        for t in range(s + 1):
            offsets.extend(combinations(range(m), t))
        off_masks = [sum(1 << j for j in A) for A in offsets]

        lab=list(labels(m,D))
        assert sorted(lab)==list(combinations(range(m),D))
        test_idxs=range(n0)
        for i in test_idxs:
            coins = [rng.randint(0, 1) for _ in range(G * m)]
            in_bits = [(i >> b) & 1 for b in range(len(idx_w))] + coins
            res_q = eval_circuit(cq, in_bits, q2_w + E_w + copy_w)
            q2_bits = res_q[:G * m]
            E_bits = res_q[G * m:G * m + m]
            copy_bits = res_q[G * m + m:]
            assert tuple(j for j,b in enumerate(E_bits) if b)==lab[i//(G*k)]
            assert copy_bits==in_bits[:(k-1).bit_length()]
            delta=[int(t//m==(i//k)%G and t%m in lab[i//(G*k)]) for t in range(G*m)]
            assert q2_bits==[x^y for x,y in zip(coins,delta)]
            assert eval_circuit(cq,in_bits[:len(idx_w)]+[0]*(G*m),q2_w)==delta
            rd1 = []
            rd2 = []
            for grp in range(G):
                c1 = sum(coins[grp * m + j] << j for j in range(m))
                c2 = sum(q2_bits[grp * m + j] << j for j in range(m))
                for om in off_masks:
                    rd1.extend(tables[grp][c1 ^ om])
                    rd2.extend(tables[grp][c2 ^ om])
            Y1 = eval_circuit(ca, coins + rd1, ans_w)
            Y2 = eval_circuit(ca, q2_bits + rd2, ans_w)
            out_bit = eval_circuit(cr, E_bits + copy_bits + Y1 + Y2, [out_r])[0]
            assert out_bit == db[i], f"PIR mismatch at i={i}"

        summary.append({
            "m": m, "D": D, "g": g, "k": k, "n0": n0,
            "checked_indices": len(test_idxs),
            "GP_lane": gp_lane_built, "GQ": gq_built, "GA": ga_built, "GR": gr_built,
        })
    return {"status": "PASS", "cases": summary}




HEADLINE_PARAMS = {"24": [37, 13, 1, 32]}


def main():
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 24, "part": 0, "parts": 1}
    mode = req["mode"]
    k_exp = int(req["k"])
    if mode == "small_case_test":
        print(json.dumps(small_case_test(), indent=2))
        return
    if mode == "certify":
        m, D, a, g = HEADLINE_PARAMS[str(k_exp)]
        print(json.dumps(certify_real_size(m, D), indent=2))
        return
    if mode == "size":
        m, D, a, g = HEADLINE_PARAMS[str(k_exp)]
        pt, scores = point_record(m, D, a, g)
        out = {
            "k": k_exp,
            "n": str(10 ** k_exp),
            "pts": [pt],
            "conversion": {"kind": "pad", "x": pt["id"], "y": "", "a": "1", "b": "1"},
            "exact_scores": scores,
        }
        print(json.dumps(out, indent=2))
        return
    raise ValueError(f"Unknown mode: {mode}")


if __name__ == "__main__":
    main()
