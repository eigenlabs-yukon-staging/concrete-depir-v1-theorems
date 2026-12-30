#!/usr/bin/env python3
"""Cost script: two-server PIR with CHAINED subset-XOR tables (group size g), rules.md rev 6.4.

Standard library only, exact integers, deterministic.

  point(n0, g)         -> the cost theorem of proof.md section 0
  native_points()      -> the declared native points: n0 = 10^k (k = 9..24) for g = 2..9
  small_case_test()    -> decoder, query (exhaustive function + replacement scan), full-size query counts,
                          reconstruction (all copy numbers), preprocessing structure, closed forms
  test_answer_symbolic() -> preprocessing + answer circuits (with read nodes) evaluated symbolically for ALL
                          databases on every query vector at small parameters, plus a replacement scan of the
                          answer gates

stdin JSON entrypoint (Yukon initial runs):
  {"mode": "small_case_test", "k": 9}
  {"mode": "answer_symbolic", "k": 9}
  {"mode": "size", "k": K}   -> native points at n = 10^K (headline first: g = 2)
"""
import random
from array import array

W = 32768          # bits per block (4 KiB)
LOGW = 15          # W = 2^LOGW
SEL_LO = 8         # selector: low 8 bits of the copy number c are decoded, high 7 bits drive a mux tree
SEL_HI = LOGW - SEL_LO


# ============================================================================ closed forms (proof.md section 0)
def blocks(n0):
    """N = ceil(n0 / w) data blocks and r = n0 - (N - 1) w bits in the last one (1 <= r <= w)."""
    if n0 <= W:
        raise ValueError("needs n0 > w")
    N = -(-n0 // W)
    r = n0 - (N - 1) * W
    return N, r


def check_runs(n0, runs):
    """A composition of the N data blocks, given as a run-length list [(size, count), ...] in group order (any
    composition has such a list).  Valid iff sizes >= 1, counts >= 1, sum of size * count = N, at least two groups
    and the last group has >= 2 blocks (proof.md section 0)."""
    N, r = blocks(n0)
    if not runs or any(sz < 1 or ct < 1 for sz, ct in runs):
        raise ValueError("sizes and counts must be >= 1")
    if sum(sz * ct for sz, ct in runs) != N:
        raise ValueError("composition does not sum to N")
    if sum(ct for sz, ct in runs) < 2 or runs[-1][0] < 2:
        raise ValueError("needs at least two groups and a last group of >= 2 blocks")
    return runs


def expand(runs):
    """The explicit list of group sizes."""
    return [sz for sz, ct in runs for _ in range(ct)]


def composition(n0, g, a=0):
    """The listed family C(g, a) as a run-length list: the LAST a groups have g + 1 blocks; the remaining
    M = N - (g + 1) a blocks form ceil(M / g) groups of g blocks except the FIRST, which has
    g_0 = M - g (ceil(M/g) - 1) in [1, g] blocks."""
    N, r = blocks(n0)
    if g < 1 or a < 0:
        raise ValueError("needs g >= 1, a >= 0")
    M = N - (g + 1) * a
    if M < 0:
        raise ValueError("too many large groups")
    runs = []
    if M > 0:
        Gp = -(-M // g)
        runs.append((M - g * (Gp - 1), 1))
        if Gp > 1:
            runs.append((g, Gp - 1))
    if a > 0:
        runs.append((g + 1, a))
    return check_runs(n0, runs)


def group_sizes(n0, g, a=0):
    return expand(composition(n0, g, a))


def group_starts(sizes):
    st, u = [], 0
    for gk in sizes:
        st.append(u)
        u += gk
    return st


def table_bases(sizes):
    """Base storage block of table k: b_0 = 0, b_{k+1} = b_k + 2^{g_k} - 1.  Returns (bases, T)."""
    b, out = 0, []
    for gk in sizes:
        out.append(b)
        b += (1 << gk) - 1
    return out, b + 1


_F_MEMO = {}


def F(M):
    """Exact gate count of the range decoder RDEC(M) of proof.md section 4.1 (outputs [t = v] for v in [0, M],
    input t in [0, M] on k = bitlen(M) wires)."""
    if M < 1:
        raise ValueError("F needs M >= 1")
    if M in _F_MEMO:
        return _F_MEMO[M]
    k = M.bit_length()
    if M == 1:
        val = 0
    elif M == 2:
        val = 1
    else:
        kL = k // 2
        R = M & ((1 << kL) - 1)
        val = F((1 << kL) - 1) + F(M >> kL) + (M + 1) - (1 if R == 0 else 0)
    _F_MEMO[M] = val
    return val




def GQ_formula(n0):
    N, _ = blocks(n0)
    return F(N - 1) + N


def GR_formula():
    return (W + (1 << SEL_HI) * ((1 << (SEL_LO + 1)) - 1) + F((1 << SEL_LO) - 1)
            + 3 * ((1 << SEL_HI) - 1))


def _counts(runs):
    """(G, T, g_0, g_last) of a composition: G groups, T = 1 + sum (2^{g_k} - 1) storage blocks."""
    G = sum(ct for sz, ct in runs)
    T = 1 + sum(ct * ((1 << sz) - 1) for sz, ct in runs)
    return G, T, runs[0][0], runs[-1][0]


def costs_of_runs(n0, runs):
    """The cost theorem of proof.md section 0, for ANY valid composition (run-length list)."""
    N, r = blocks(n0)
    check_runs(n0, runs)
    G, T, g0, gL = _counts(runs)
    return dict(S=W * T, R=G, B=G, U=G * W, GA=(G - 1) * W,
                GP=W * (T - 1 - g0) - (1 << (gL - 1)) * (W - r), Cq=N, Ca=W)


def nblocks_formula(n0, runs):
    return _counts(check_runs(n0, runs))[1]


def S_formula(n0, runs):
    return costs_of_runs(n0, runs)["S"]


def GA_formula(n0, runs):
    return costs_of_runs(n0, runs)["GA"]


def GP_formula(n0, runs):
    return costs_of_runs(n0, runs)["GP"]


def point_runs(n0, runs, label):
    server = costs_of_runs(n0, runs)
    return dict(family="xor-tables", variant="ctab-" + label, params=dict(n0=n0, runs=runs, label=label), n0=n0,
                servers=[dict(server), dict(server)], GQ=GQ_formula(n0), GR=GR_formula(),
                kc="perfect", kp="perfect")


def point(n0, g, a=0):
    p = point_runs(n0, composition(n0, g, a), "g%d-a%d" % (g, a))
    p["params"].update(g=g, a=a)
    return p


def scores(p):
    s = p["servers"]
    return dict(W=max(W * x["R"] + x["GA"] for x in s), S=max(x["S"] for x in s),
                C=max(x["Cq"] + x["Ca"] for x in s), L=p["GQ"] + p["GR"],
                P=max(x["S"] + x["GP"] for x in s))


GRID_K = list(range(9, 25))
LIST_G = list(range(2, 10))
SIGMAS = (2, 4, 16, 64)


def sigma_optimal(n0, sigma):
    """The (g, a) minimising W subject to S <= sigma * n0 (S grows and W falls with a, for fixed g)."""
    N, r = blocks(n0)
    best = None
    for g in range(1, 12):
        def ok(a):
            try:
                return costs_of_runs(n0, composition(n0, g, a))["S"] <= sigma * n0
            except ValueError:
                return False
        if not ok(0):
            continue
        lo, hi = 0, N // (g + 1)
        while lo < hi:                       # largest feasible a
            mid = (lo + hi + 1) // 2
            if ok(mid):
                lo = mid
            else:
                hi = mid - 1
        p = point(n0, g, lo)
        key = (scores(p)["W"], scores(p)["S"])
        if best is None or key < best[0]:
            best = (key, g, lo)
    return best[1], best[2]


def listed_params(k):
    """Native points at n = 10^k: uniform g = 2..9 (a = 0), then the W-optimal compositions within storage
    budgets sigma = 2, 4, 16, 64 (duplicates removed)."""
    out = [(g, 0) for g in LIST_G]
    for sg in SIGMAS:
        ga = sigma_optimal(10 ** k, sg)
        if ga not in out:
            out.append(ga)
    return out


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(10 ** k, g, a) for k in GRID_K for (g, a) in listed_params(k)]




# ============================================================================ circuit builder (proof.md section 4)
class Circuit:
    """Boolean circuit over 2-input gates.  Nodes: ("in",), ("g", table, a, b), ("read", base, offset_lits, w).
    A literal is (node, neg).  Negations are absorbed into the 4-bit truth table of the consuming gate, so the
    builder never creates a standalone NOT node; identical gates are merged.  Gate table bit (2x + y) = f(x, y)."""

    def __init__(self):
        self.nodes = []
        self.memo = {}

    def input(self):
        self.nodes.append(("in",))
        return (len(self.nodes) - 1, False)

    def read(self, base, offset_lits, width=W):
        """A read node: block address = base + int(offset bits), offset_lits LSB first.  Returns w literals."""
        self.nodes.append(("read", base, tuple(offset_lits), width))
        rid = len(self.nodes) - 1
        outs = []
        for p in range(width):
            self.nodes.append(("rbit", rid, p))
            outs.append((len(self.nodes) - 1, False))
        return rid, outs

    def gate(self, table, la, lb):
        a, na = la
        b, nb = lb
        if a == b:
            raise AssertionError("gate with identical inputs is never built by these procedures")
        t = 0
        for x in (0, 1):
            for y in (0, 1):
                if (table >> (2 * (x ^ na) + (y ^ nb))) & 1:
                    t |= 1 << (2 * x + y)
        if a > b:
            a, b = b, a
            t = sum(((t >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if t in (0, 15, 0b1100, 0b0011, 0b1010, 0b0101):
            raise AssertionError("degenerate gate is never built by these procedures")
        key = ("g", t, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return (self.memo[key], False)

    def AND(self, a, b):
        return self.gate(0b1000, a, b)

    def XOR(self, a, b):
        return self.gate(0b0110, a, b)

    def MUX(self, s, a, b):
        """s ? b : a  =  a XOR (s AND (a XOR b)), 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def reachable(self, out_lits):
        seen, stack = set(), [o[0] for o in out_lits]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            nd = self.nodes[v]
            if nd[0] == "g":
                stack += [nd[2], nd[3]]
            elif nd[0] == "rbit":
                stack.append(nd[1])
            elif nd[0] == "read":
                stack += [o[0] for o in nd[2]]
        return seen

    def count(self, out_lits):
        """(gates, read nodes) reachable from the outputs."""
        seen = self.reachable(out_lits)
        g = sum(1 for v in seen if self.nodes[v][0] == "g")
        rd = sum(1 for v in seen if self.nodes[v][0] == "read")
        return g, rd

    def evaluate(self, in_vals, out_lits, store=None):
        """Evaluate on one execution.  in_vals: dict input-node -> bit.  store: list of blocks (ints) for reads."""
        val = {}
        for i, nd in enumerate(self.nodes):
            k = nd[0]
            if k == "in":
                val[i] = in_vals.get(i, 0)
            elif k == "g":
                val[i] = (nd[1] >> (2 * val[nd[2]] + val[nd[3]])) & 1
            elif k == "read":
                off = sum((val[o] ^ ng) << j for j, (o, ng) in enumerate(nd[2]))
                addr = nd[1] + off
                assert 0 <= addr < len(store), "read address out of range"
                val[i] = (addr, store[addr])
            elif k == "rbit":
                val[i] = (val[nd[1]][1] >> nd[2]) & 1
        return [val[o] ^ ng for (o, ng) in out_lits], {i: val[i][0] for i, nd in enumerate(self.nodes)
                                                         if nd[0] == "read"}

    def evaluate_sliced(self, cols, out_lits, mask):
        """Bit-sliced evaluation (no read nodes): cols maps input-node -> int column over executions."""
        val = {}
        for i, nd in enumerate(self.nodes):
            k = nd[0]
            if k == "in":
                val[i] = cols.get(i, 0)
            elif k == "g":
                t, a, b = nd[1], val[nd[2]], val[nd[3]]
                o = 0
                if t & 1:
                    o |= ~a & ~b
                if t & 2:
                    o |= ~a & b
                if t & 4:
                    o |= a & ~b
                if t & 8:
                    o |= a & b
                val[i] = o & mask
        return [(val[o] ^ (mask if ng else 0)) for (o, ng) in out_lits]


def NEG(l):
    return (l[0], not l[1])


def rdec(c, bits, M):
    """Range decoder RDEC(M) (proof.md section 4.1).  bits: k = bitlen(M) literals of t, LSB first, with
    t in [0, M] on every valid execution.  Returns literals d_v = [t = v] for v = 0..M."""
    k = M.bit_length()
    assert len(bits) == k and M >= 1
    if M == 1:
        return [NEG(bits[0]), bits[0]]
    if M == 2:
        # valid t in {0, 1, 2}: t0 and t1 are never both 1
        return [c.AND(NEG(bits[0]), NEG(bits[1])), bits[0], bits[1]]
    kL = k // 2
    R = M & ((1 << kL) - 1)
    Ht = M >> kL
    lo = rdec(c, bits[:kL], (1 << kL) - 1)
    hi = rdec(c, bits[kL:], Ht)
    out = []
    for v in range(M + 1):
        H, lv = v >> kL, v & ((1 << kL) - 1)
        if H == Ht and R == 0:
            out.append(hi[H])           # only lv = 0 is valid in the top row: [t = v] = [hi = Ht]
        else:
            out.append(c.AND(hi[H], lo[lv]))
    return out


def build_query(n0):
    """Query circuit: inputs t (h = bitlen(N-1) wires) and N coins z; outputs q1 = z and q2 = z XOR e_t."""
    N, _ = blocks(n0)
    h = (N - 1).bit_length()
    c = Circuit()
    t = [c.input() for _ in range(h)]
    z = [c.input() for _ in range(N)]
    d = rdec(c, t, N - 1)
    q2 = [c.XOR(z[u], d[u]) for u in range(N)]
    return c, t, z, list(z), q2


def build_preprocess(n0, runs):
    """Preprocessing circuit.  Inputs: the n0 database bits (data block u, position p = input u w + p).  Outputs:
    the S stored bits in storage order (None = the constant 0).  Table k (group k = data blocks s_k .. s_k + g_k - 1, s_k = g_0 + ... + g_{k-1})
    occupies storage blocks b_k .. b_k + 2^{g_k} - 1; entry o is T_k[o] = P_k XOR L_k(o), P_k = XOR of the data
    blocks before group k, L_k(o) = XOR of x_{s_k+j} over the bits j of o.  T_k[0] = T_{k-1}[top] is shared.
    Entry o >= 1 is built as T_k[o - 2^j] XOR x_{s_k+j} (j = top bit of o): one XOR per position, except table 0's
    single-bit entries (T_0[2^j] = x_j, wiring) and positions p >= r of x_{N-1} (constant 0, wiring)."""
    N, r = blocks(n0)
    sizes = expand(check_runs(n0, runs))
    st = group_starts(sizes)
    c = Circuit()
    x = [c.input() for _ in range(n0)]
    xb = lambda u, p: x[u * W + p] if u * W + p < n0 else None        # None = constant 0
    prev = [None] * W                                                  # T_0[0] = P_0 = 0
    out = list(prev)
    for k, gk in enumerate(sizes):
        ent = {0: prev}
        for o in range(1, 1 << gk):
            j = o.bit_length() - 1
            base, u = ent[o - (1 << j)], st[k] + j
            row = []
            for p in range(W):
                a, b = base[p], xb(u, p)
                row.append(b if a is None else (a if b is None else c.XOR(a, b)))
            ent[o] = row
            out.extend(row)
        prev = ent[(1 << gk) - 1]
    return c, x, out


def build_answer(n0, runs):
    """Answer circuit of one server: input q (N wires).  Read node k: base b_k, offset the g_k query wires of
    group k (LSB first).  Output a_p = XOR over k of read k's wire p (left-to-right chain)."""
    N, r = blocks(n0)
    sizes = expand(check_runs(n0, runs))
    G = len(sizes)
    st = group_starts(sizes)
    bases, nb = table_bases(sizes)
    c = Circuit()
    q = [c.input() for _ in range(N)]
    rows = []
    for k, gk in enumerate(sizes):
        _, outs = c.read(bases[k], [q[st[k] + j] for j in range(gk)])
        rows.append(outs)
    a = []
    for p in range(W):
        acc = rows[0][p]
        for k in range(1, G):
            acc = c.XOR(acc, rows[k][p])
        a.append(acc)
    return c, q, a


def build_selector(c, y, cw):
    """Output y[c] for c given LSB first on 15 wires: decode low SEL_LO bits, AND-XOR per high value, then a mux
    tree on the high SEL_HI bits."""
    B = rdec(c, cw[:SEL_LO], (1 << SEL_LO) - 1)
    inner = []
    for hh in range(1 << SEL_HI):
        acc = None
        for l in range(1 << SEL_LO):
            term = c.AND(B[l], y[(hh << SEL_LO) + l])
            acc = term if acc is None else c.XOR(acc, term)
        inner.append(acc)
    level = inner
    for j in range(SEL_HI):                         # mux tree, bit SEL_LO + j selects between pairs
        s = cw[SEL_LO + j]
        level = [c.MUX(s, level[2 * u], level[2 * u + 1]) for u in range(len(level) // 2)]
    assert len(level) == 1
    return level[0]


def build_reconstruct():
    c = Circuit()
    a1 = [c.input() for _ in range(W)]
    a2 = [c.input() for _ in range(W)]
    cw = [c.input() for _ in range(LOGW)]
    y = [c.XOR(a1[p], a2[p]) for p in range(W)]
    out = build_selector(c, y, cw)
    return c, a1, a2, cw, out


# ============================================================================ small-case tests (rules section 8.5)
def _scan_query_single_gate(c, t, z, outs, N):
    """Exhaustive single-gate replacement scan ({0, 1, a, ~a, b, ~b}) of a query circuit over all valid
    executions (t in [0, N), every coin vector z).  Returns the list of removable gates (must be empty)."""
    h = len(t)
    E = N << N
    mask = (1 << E) - 1
    cols = {}
    for j in range(h):
        col = 0
        for e in range(E):
            if ((e >> N) >> j) & 1:
                col |= 1 << e
        cols[t[j][0]] = col
    for u in range(N):
        col = 0
        for e in range(E):
            if (e >> u) & 1:
                col |= 1 << e
        cols[z[u][0]] = col
    out_nodes = [o for o in outs]
    base = c.evaluate_sliced(cols, out_nodes, mask)
    reach = c.reachable(outs)
    gates = [v for v in sorted(reach) if c.nodes[v][0] == "g"]
    # values of every node
    val = {}
    for i, nd in enumerate(c.nodes):
        if nd[0] == "in":
            val[i] = cols.get(i, 0)
        else:
            tt, a, b = nd[1], val[nd[2]], val[nd[3]]
            o = 0
            if tt & 1:
                o |= ~a & ~b
            if tt & 2:
                o |= ~a & b
            if tt & 4:
                o |= a & ~b
            if tt & 8:
                o |= a & b
            val[i] = o & mask
    found = []
    for g in gates:
        nd = c.nodes[g]
        cands = [0, mask, val[nd[2]], (~val[nd[2]]) & mask, val[nd[3]], (~val[nd[3]]) & mask]
        for rep in cands:
            v2 = dict(val)
            v2[g] = rep
            for i in range(g + 1, len(c.nodes)):
                ndi = c.nodes[i]
                if ndi[0] != "g":
                    continue
                tt, a, b = ndi[1], v2[ndi[2]], v2[ndi[3]]
                o = 0
                if tt & 1:
                    o |= ~a & ~b
                if tt & 2:
                    o |= ~a & b
                if tt & 4:
                    o |= a & ~b
                if tt & 8:
                    o |= a & b
                v2[i] = o & mask
            if all(((v2[o] ^ (mask if ng else 0)) == bv) for (o, ng), bv in zip(out_nodes, base)):
                found.append((g, rep))
    return found


def test_query(verbose=False):
    checked = 0
    # (1) exhaustive function + single-gate scan for N = 2..10 (every t in [0, N), every z in {0,1}^N)
    for N in range(2, 11):
        n0 = (N - 1) * W + 1
        c, t, z, q1, q2 = build_query(n0)
        g, _ = c.count(q1 + q2)
        assert g == GQ_formula(n0), ("GQ count", N, g, GQ_formula(n0))
        h = len(t)
        E = N << N
        mask = (1 << E) - 1
        cols = {}
        for j in range(h):
            cols[t[j][0]] = sum(1 << e for e in range(E) if ((e >> N) >> j) & 1)
        for u in range(N):
            cols[z[u][0]] = sum(1 << e for e in range(E) if (e >> u) & 1)
        outv = c.evaluate_sliced(cols, q1 + q2, mask)
        for e in range(E):
            tv, zv = e >> N, e & ((1 << N) - 1)
            got1 = sum(((outv[u] >> e) & 1) << u for u in range(N))
            got2 = sum(((outv[N + u] >> e) & 1) << u for u in range(N))
            assert got1 == zv and got2 == zv ^ (1 << tv), ("query function", N, tv, zv)
            checked += 2 * N
        bad = _scan_query_single_gate(c, t, z, q1 + q2, N)
        assert not bad, ("removable query gate", N, bad[:3])
    # (2) decoder function on every valid t and gate count, for every M = 1..1100 and selected larger M
    #     (includes M = 30517, the 10^9 instance, and the selector's full decoder M = 255)
    Ms = list(range(1, 1101)) + [2047, 2048, 4095, 4096, 4097, 30517, (1 << SEL_LO) - 1]
    for M in Ms:
        c = Circuit()
        k = M.bit_length()
        bits = [c.input() for _ in range(k)]
        d = rdec(c, bits, M)
        live = [x for x in d if c.nodes[x[0]][0] == "g"]
        g, _ = c.count(d) if live else (0, 0)
        assert g == F(M), ("F count", M, g, F(M))
        E = M + 1
        mask = (1 << E) - 1
        cols = {bits[j][0]: sum(1 << e for e in range(E) if (e >> j) & 1) for j in range(k)}
        outv = c.evaluate_sliced(cols, d, mask)
        for v in range(M + 1):
            assert outv[v] == (1 << v), ("decoder function", M, v)
            checked += E
    # (3) gate count of the full query circuit at listed sizes that are buildable (10^9 .. 10^10)
    for kk in (9, 10):
        n0 = 10 ** kk
        c, t, z, q1, q2 = build_query(n0)
        g, _ = c.count(q1 + q2)
        assert g == GQ_formula(n0), ("GQ count at 10^%d" % kk, g, GQ_formula(n0))
    return checked


def test_reconstruct(rng):
    c, a1, a2, cw, out = build_reconstruct()
    g, _ = c.count([out])
    assert g == GR_formula(), ("GR count", g, GR_formula())
    # every c in [0, w) (bit-sliced in chunks of 4096 copy numbers, for memory), several (a1, a2) pairs including
    # one-hot patterns
    CH = 4096
    mask = (1 << CH) - 1
    checked = 0
    trials = [rng.getrandbits(W) for _ in range(6)] + [1, 1 << (W - 1), (1 << W) - 1]
    for tv in trials:
        sv = rng.getrandbits(W)
        x1, x2 = sv, sv ^ tv                    # a1 XOR a2 = tv
        for c0 in range(0, W, CH):
            cols = {cw[j][0]: sum(1 << e for e in range(CH) if ((c0 + e) >> j) & 1) for j in range(LOGW)}
            for p in range(W):
                cols[a1[p][0]] = mask if (x1 >> p) & 1 else 0
                cols[a2[p][0]] = mask if (x2 >> p) & 1 else 0
            o = c.evaluate_sliced(cols, [out], mask)[0]
            # execution e has c = c0 + e, expected output bit c0 + e of tv
            assert o == (tv >> c0) & mask, "reconstruct function"
            checked += CH
    return checked


def _tag_eval(c, live, inval, store=None, nstore=None):
    """Symbolic evaluation with position tags.  A database-dependent wire is ("l", ubits, const, p): the XOR of
    data bits x_u[p] (u in ubits) plus const, all at the SAME position p (asserted at every gate); a
    query-determined wire is ("c", bit)."""
    val = {}
    for i in live:
        nd = c.nodes[i]
        k = nd[0]
        if k == "in":
            val[i] = inval[i]
        elif k == "read":
            offs = []
            for (o, ng) in nd[2]:
                assert val[o][0] == "c", "read address depends on the database"
                offs.append(val[o][1] ^ ng)
            addr = nd[1] + sum(bt << j for j, bt in enumerate(offs))
            assert 0 <= addr < nstore, "read address out of range"
            val[i] = ("read", addr)
        elif k == "rbit":
            ub, cst = store(val[nd[1]][1], nd[2])
            val[i] = ("l", ub, cst, nd[2])
        else:
            tt, a, b = nd[1], val[nd[2]], val[nd[3]]
            if a[0] == "c" and b[0] == "c":
                val[i] = ("c", (tt >> (2 * a[1] + b[1])) & 1)
            elif a[0] == "l" and b[0] == "l":
                assert tt in (6, 9), "non-linear gate on two database-dependent wires"
                assert a[3] == b[3], "gate mixes positions"
                val[i] = ("l", a[1] ^ b[1], a[2] ^ b[2] ^ (1 if tt == 9 else 0), a[3])
            else:
                if a[0] == "l":
                    lin, cb = a, b[1]
                    f0, f1 = (tt >> cb) & 1, (tt >> (2 + cb)) & 1
                else:
                    lin, cb = b, a[1]
                    f0, f1 = (tt >> (2 * cb)) & 1, (tt >> (2 * cb + 1)) & 1
                val[i] = ("c", f0) if f0 == f1 else ("l", lin[1], lin[2] ^ f0, lin[3])
    return val


# (n0, composition as a run-length list): N = 3..6; first groups of 1..4 blocks, last groups of 2..4 blocks, middle
# groups of size 1..3, compositions inside and outside the listed family C(g, a), r = w and r < w
TEST_CASES = [(2 * W + 1, [(1, 1), (2, 1)]), (3 * W, [(1, 1), (2, 1)]), (3 * W + 5, [(2, 2)]),
              (4 * W - 3, [(2, 2)]), (5 * W + 7, [(2, 3)]), (3 * W + 1, [(1, 1), (3, 1)]),
              (4 * W + 5, [(2, 1), (3, 1)]), (4 * W + 1, [(1, 1), (4, 1)]), (5 * W + 3, [(1, 1), (2, 1), (3, 1)]),
              (5 * W, [(1, 1), (2, 2)]), (3 * W + 2, [(1, 2), (2, 1)]), (5 * W + 9, [(3, 1), (1, 1), (2, 1)]),
              (6 * W - 1, [(2, 1), (1, 2), (2, 1)]), (4 * W + 3, [(1, 1), (2, 1), (2, 1)])]


def _expected_entry_ubits(n0, runs):
    """Storage block -> data-block set (bitmask over u) of proof.md section 1."""
    sizes = expand(runs)
    st = group_starts(sizes)
    bases, nb = table_bases(sizes)
    exp = [0] * nb
    P = 0
    for k, gk in enumerate(sizes):
        for o in range(1 << gk):
            L = 0
            for j in range(gk):
                if (o >> j) & 1:
                    L |= 1 << (st[k] + j)
            exp[bases[k] + o] = P ^ L
        P ^= ((1 << gk) - 1) << st[k]
    return exp


def test_answer_symbolic():
    """For each small (n0, g): (1) the preprocessing circuit is built, its gate count checked (= G_P) and every
    stored bit evaluated symbolically with position tags; stored block b, position p must be exactly the data
    blocks of T_k[o] at position p (x_{N-1}[p] = 0 for p >= r), as in proof.md; (2) the answer circuit with its
    read nodes is evaluated symbolically over those stored forms on EVERY query vector (counts G_A, R = G,
    distinct addresses <= G); (3) for every t and every coin vector z, a(z) XOR a(z XOR e_t) is exactly x_t[p] at
    every position p -- correctness for ALL databases."""
    checked = 0
    for (n0, runs) in TEST_CASES:
        N, r = blocks(n0)
        sizes = expand(check_runs(n0, runs))
        G = len(sizes)
        bases, nb = table_bases(sizes)
        assert nb == nblocks_formula(n0, runs)
        pc, px, pout = build_preprocess(n0, runs)
        assert len(pout) == S_formula(n0, runs)
        live_out = [o for o in pout if o is not None]
        gp, _ = pc.count(live_out)
        assert gp == GP_formula(n0, runs), ("GP", n0, runs, gp)
        pl = sorted(pc.reachable(live_out) | {l[0] for l in px})
        xin = {l[0]: ("l", 1 << (pos // W), 0, pos % W) for pos, l in enumerate(px)}
        pv = _tag_eval(pc, pl, xin)
        exp = _expected_entry_ubits(n0, runs)
        st_ub = [array('H') for _ in range(nb)]
        for b in range(nb):
            for p in range(W):
                o = pout[b * W + p]
                want = exp[b] & ~((1 << (N - 1)) if p >= r else 0)
                if o is None:
                    assert want == 0, ("stored constant", n0, g, b, p)
                    st_ub[b].append(0)
                    continue
                v = pv[o[0]]
                assert v[0] == "l" and v[3] == p and v[2] ^ o[1] == 0 and v[1] == want, ("stored", n0, g, b, p)
                st_ub[b].append(v[1])
        del pc, px, pout, pv
        ac, aq, aout = build_answer(n0, runs)
        ga, rd = ac.count(aout)
        assert ga == GA_formula(n0, runs) and rd == G, ("GA", n0, runs, ga, rd)
        live = sorted(ac.reachable(aout) | {l[0] for l in aq})
        store = lambda b, p: (st_ub[b][p], 0)
        forms = {}
        for qv in range(1 << N):
            inval = {l[0]: ("c", (qv >> u) & 1) for u, l in enumerate(aq)}
            val = _tag_eval(ac, live, inval, store, nb)
            fa = array('H')
            for p, (o, ng) in enumerate(aout):
                v = val[o]
                assert v[0] == "l" and v[3] == p and v[2] ^ ng == 0
                fa.append(v[1])
            forms[qv] = fa
            addrs = {v[1] for v in val.values() if v[0] == "read"}
            assert len(addrs) <= G
        for tv in range(N):
            for zv in range(1 << N):
                A, B = forms[zv], forms[zv ^ (1 << tv)]
                for p in range(W):
                    want = (1 << tv) if tv * W + p < n0 else 0
                    assert A[p] ^ B[p] == want, ("answer identity", n0, g, tv, zv, p)
                checked += W
        del forms, ac
    return checked


def test_answer_scan():
    """Replacement scan of the answer gates of position p (p = 0 and p = w - 1) on REAL executions: every query
    vector and every database that is zero outside position p (all 2^N values of x_u[p]).  Each gate in the cone
    of output a_p is replaced by 0, 1, and by every existing wire that is not its descendant (query wires, read
    wires of position p, other gates) and its negation; the output a_p must change on some execution."""
    checked = 0
    for (n0, runs) in TEST_CASES:
        N, r = blocks(n0)
        G = len(expand(runs))
        exp = _expected_entry_ubits(n0, runs)
        ac, aq, aout = build_answer(n0, runs)
        for p in (0, W - 1):
            live = sorted(ac.reachable([aout[p]]) | {l[0] for l in aq})
            execs = [(qv, xv) for qv in range(1 << N) for xv in range(1 << N)
                     if not (p >= r and (xv >> (N - 1)) & 1)]
            E = len(execs)
            mask = (1 << E) - 1
            col = {}
            for i in live:
                nd = ac.nodes[i]
                if nd[0] == "in":
                    u = [l[0] for l in aq].index(i)
                    col[i] = sum(((qv >> u) & 1) << e for e, (qv, xv) in enumerate(execs))
                elif nd[0] == "read":
                    col[i] = None
                elif nd[0] == "rbit":
                    rd = ac.nodes[nd[1]]
                    cc = 0
                    for e, (qv, xv) in enumerate(execs):
                        off = sum((((qv >> [l[0] for l in aq].index(o)) & 1) ^ ng) << j
                                  for j, (o, ng) in enumerate(rd[2]))
                        ub = exp[rd[1] + off]
                        if bin(ub & xv).count("1") & 1:
                            cc |= 1 << e
                    col[i] = cc
                else:
                    tt, x1, x2 = nd[1], col[nd[2]], col[nd[3]]
                    v = 0
                    for (aa, bb) in ((0, 0), (0, 1), (1, 0), (1, 1)):
                        if (tt >> (2 * aa + bb)) & 1:
                            v |= (x1 if aa else ~x1 & mask) & (x2 if bb else ~x2 & mask)
                    col[i] = v
            gates = [i for i in live if ac.nodes[i][0] == "g"]
            assert len(gates) == G - 1
            o_node, o_ng = aout[p]

            def out_with(gi, cv):
                cc = dict(col)
                cc[gi] = cv
                for i in gates:
                    if i > gi:
                        nd = ac.nodes[i]
                        tt, x1, x2 = nd[1], cc[nd[2]], cc[nd[3]]
                        v = 0
                        for (aa, bb) in ((0, 0), (0, 1), (1, 0), (1, 1)):
                            if (tt >> (2 * aa + bb)) & 1:
                                v |= (x1 if aa else ~x1 & mask) & (x2 if bb else ~x2 & mask)
                        cc[i] = v
                return cc[o_node]
            base = col[o_node]
            wires = [i for i in live if col[i] is not None]
            for gi in gates:
                desc = {gi}
                for i in gates:
                    nd = ac.nodes[i]
                    if nd[2] in desc or nd[3] in desc:
                        desc.add(i)
                cands = [0, mask] + [col[i] for i in wires if i not in desc] + \
                        [~col[i] & mask for i in wires if i not in desc]
                for cv in cands:
                    assert out_with(gi, cv) != base, ("removable answer gate", n0, g, p, gi)
                checked += len(cands)
        del ac
    return checked


def test_preprocess_structure():
    """Every preprocessing gate is an XOR of two position-p forms with disjoint non-empty data-block supports, and
    no two gates compute the same (form, position)."""
    checked = 0
    for (n0, runs) in TEST_CASES[:4] + TEST_CASES[8:10] + TEST_CASES[11:13]:
        pc, px, pout = build_preprocess(n0, runs)
        live_out = [o for o in pout if o is not None]
        pl = sorted(pc.reachable(live_out) | {l[0] for l in px})
        xin = {l[0]: ("l", 1 << (pos // W), 0, pos % W) for pos, l in enumerate(px)}
        pv = _tag_eval(pc, pl, xin)
        seen = set()
        for i in pl:
            nd = pc.nodes[i]
            if nd[0] == "g":
                a, b = pv[nd[2]], pv[nd[3]]
                assert a[1] and b[1] and not (a[1] & b[1]), "preprocessing gate inputs not disjoint"
                key = (pv[i][1], pv[i][3])
                assert key not in seen, "two preprocessing gates compute the same form"
                seen.add(key)
                checked += 1
        del pc, px, pout, pv
    return checked


def small_case_test(verbose=False):
    rng = random.Random(20261230)
    total = 0
    total += test_query(verbose)
    total += test_reconstruct(rng)
    total += test_preprocess_structure()
    total += test_answer_scan()
    for p in native_points():
        n0, g, a = p["params"]["n0"], p["params"]["g"], p["params"]["a"]
        comp = composition(n0, g, a)
        G, T, g0, gL = _counts(comp)
        if G < 10 ** 5:
            sizes = expand(comp)
            assert len(sizes) == G and sizes[0] == g0 and sizes[-1] == gL
            assert table_bases(sizes)[1] == T
        assert scores(p)["W"] == W * (2 * G - 1)
        assert gL >= 2 and G >= 2
        assert p["servers"][0]["S"] <= max(1000 * n0, 10 ** 14)
    # the sigma-optimal compositions respect their storage budgets
    for k in GRID_K:
        for sg in SIGMAS:
            g, a = sigma_optimal(10 ** k, sg)
            assert scores(point(10 ** k, g, a))["S"] <= sg * 10 ** k
    return total


# ============================================================================ Yukon entrypoint
def _cdp1(p):
    s1, s2 = p["servers"]
    keys = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    return {
        "id": "ctab_g%d_a%d_1e%d" % (p["params"]["g"], p["params"]["a"], len(str(p["n0"])) - 1),
        "n0": str(p["n0"]),
        "s1": [str(s1[f]) for f in keys],
        "s2": [str(s2[f]) for f in keys],
        "gq": str(p["GQ"]), "gr": str(p["GR"]),
        "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
        "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
    }


def _yukon_entrypoint():
    import json
    import sys
    raw = sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            print(p["n0"], p["params"]["g"], scores(p))
        return
    req = json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        print(json.dumps({"mode": "small_case_test", "passed": True, "checked": checked}))
    elif mode == "answer_symbolic":
        checked = test_answer_symbolic()
        print(json.dumps({"mode": "answer_symbolic", "passed": True, "checked": checked}))
    elif mode == "size":
        k = int(req["k"])
        pts = [point(10 ** k, g, a) for (g, a) in listed_params(k)]
        print(json.dumps({"mode": "size", "k": k, "count": len(pts), "pts": [_cdp1(p) for p in pts],
                          "headline_scores": {kk: str(v) for kk, v in scores(pts[0]).items()}}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
