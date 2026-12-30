#!/usr/bin/env python3
"""Cost script: telescoping-XOR two-server PIR with exact storage S = n0 (rules.md revision 6.4).

Standard library only, exact integers, deterministic.

  native_points()      -> the declared native points (one per grid size 10^9 .. 10^24, n0 = 10^k)
  point(n0)            -> the cost theorem of proof.md section 0 evaluated at n0
  small_case_test()    -> builds the circuits of proof.md section 4 with the procedures below and checks
                          (a) gate counts against the closed forms, (b) every circuit against a direct
                          computation of the function the proof states, on every valid input at small
                          parameters, (c) a single-gate {0,1,a,~a,b,~b} replacement scan of the query circuit
                          on all valid (index, coin) executions.

stdin JSON entrypoint (Yukon initial runs):
  {"mode": "small_case_test", "k": 9}  -> {"mode": ..., "passed": true, ...}
  {"mode": "answer_symbolic", "k": 9}  -> answer circuit checked symbolically for ALL databases (small n0)
  {"mode": "size", "k": K}             -> {"mode": "size", "k": K, "count": 1, "pts": [cdp1 point]}
"""
import random

W = 32768          # bits per block (4 KiB)
LOGW = 15          # W = 2^LOGW
SEL_LO = 8         # selector: low 8 bits of the copy number c are decoded, high 7 bits drive a mux tree
SEL_HI = LOGW - SEL_LO


# ============================================================================ closed forms (proof.md section 0)
def blocks(n0):
    """N = ceil(n0 / w) blocks and r = n0 - (N - 1) w bits in the last block (1 <= r <= w)."""
    if n0 <= W:
        raise ValueError("the theorem needs n0 > w = 32768")
    N = -(-n0 // W)
    r = n0 - (N - 1) * W
    return N, r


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
    # y = a1 XOR a2 (w gates); inner selection per high value hh: 2^SEL_LO ANDs + (2^SEL_LO - 1) XORs;
    # low decoder F(2^SEL_LO - 1); mux tree on the 2^SEL_HI inner results, 3 (2^SEL_HI - 1) gates.
    return (W + (1 << SEL_HI) * ((1 << (SEL_LO + 1)) - 1) + F((1 << SEL_LO) - 1)
            + 3 * ((1 << SEL_HI) - 1))


def GA_formula(n0):
    N, r = blocks(n0)
    return (N - 1) + W * (N - 2) + 2 * r


def point(n0):
    """The cost theorem (proof.md section 0) at database size n0 > w."""
    N, r = blocks(n0)
    server = dict(S=n0, R=N, B=N, U=n0, GA=GA_formula(n0), GP=0, Cq=N, Ca=W)
    return dict(family="telescoping-xor", variant="tx-S=n", params=dict(n0=n0), n0=n0,
                servers=[dict(server), dict(server)], GQ=GQ_formula(n0), GR=GR_formula(),
                kc="perfect", kp="perfect")


def scores(p):
    s = p["servers"]
    return dict(W=max(W * x["R"] + x["GA"] for x in s), S=max(x["S"] for x in s),
                C=max(x["Cq"] + x["Ca"] for x in s), L=p["GQ"] + p["GR"],
                P=max(x["S"] + x["GP"] for x in s))


GRID_K = list(range(9, 25))


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(10 ** k) for k in GRID_K]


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


def build_answer(n0):
    """Answer circuit of one server: input q (N wires); prefix XOR b; N read nodes; output a (w wires)."""
    N, r = blocks(n0)
    c = Circuit()
    q = [c.input() for _ in range(N)]
    b = [q[0]]
    for k in range(1, N):
        b.append(c.XOR(b[k - 1], q[k]))
    rows = []
    for k in range(N - 1):
        _, outs = c.read(k, [b[k]])                 # address k + b_k
        rows.append(outs)
    _, last = c.read(N - 1, [])                     # constant address N - 1
    a = []
    for p in range(W):
        acc = rows[0][p]
        for k in range(1, N - 1):
            acc = c.XOR(acc, rows[k][p])
        if p < r:                                   # positions >= r of block N-1 are beyond S (constant 0)
            acc = c.XOR(acc, c.AND(NEG(b[N - 1]), last[p]))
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
    # every c in [0, w) at once (bit-sliced), several (a1, a2) pairs including one-hot patterns
    E = W
    mask = (1 << E) - 1
    ccols = {cw[j][0]: sum(1 << e for e in range(E) if (e >> j) & 1) for j in range(LOGW)}
    checked = 0
    trials = [rng.getrandbits(W) for _ in range(6)] + [1, 1 << (W - 1), (1 << W) - 1]
    for tv in trials:
        sv = rng.getrandbits(W)
        x1, x2 = sv, sv ^ tv                    # a1 XOR a2 = tv
        cols = dict(ccols)
        for p in range(W):
            cols[a1[p][0]] = mask if (x1 >> p) & 1 else 0
            cols[a2[p][0]] = mask if (x2 >> p) & 1 else 0
        o = c.evaluate_sliced(cols, [out], mask)[0]
        # execution e has c = e, expected output bit e of tv
        assert o == tv, "reconstruct function"
        checked += E
    return checked


def test_protocol(rng):
    """End to end on small n0: the query circuit on every valid block index t and every coin vector z, the
    answer circuit (with its read nodes) on every possible query vector (each server's query takes every value
    in {0,1}^N), and the reconstruction circuit.  Checks a1 XOR a2 = block t at all w positions, the answer
    gate and read-node counts, that every address lies in [0, N), and the output bit x_i for sampled c."""
    checked = 0
    rc, ra1, ra2, rcw, rout = build_reconstruct()
    for n0 in (W + 1, W + 18944, 2 * W, 2 * W + 1, 3 * W - 7, 3 * W, 4 * W - 1):
        N, r = blocks(n0)
        qc, t, z, q1, q2 = build_query(n0)
        ac, aq, aout = build_answer(n0)
        g, rd = ac.count(aout)
        assert g == GA_formula(n0) and rd == N, ("answer counts", n0, g, rd)
        for _db in range(2):
            x = rng.getrandbits(n0)
            store = [(x >> (k * W)) & ((1 << W) - 1) for k in range(N)]
            table = {}
            for qv in range(1 << N):            # every possible query vector of a server
                av, addrs = ac.evaluate({aq[u][0]: (qv >> u) & 1 for u in range(N)}, aout, store)
                assert all(0 <= a < N for a in addrs.values())
                table[qv] = sum(bit << p for p, bit in enumerate(av))
            for tv in range(N):
                for zv in range(1 << N):
                    iv = {t[j][0]: (tv >> j) & 1 for j in range(len(t))}
                    iv.update({z[u][0]: (zv >> u) & 1 for u in range(N)})
                    qo, _ = qc.evaluate(iv, q1 + q2)
                    s1 = sum(b << u for u, b in enumerate(qo[:N]))
                    s2 = sum(b << u for u, b in enumerate(qo[N:]))
                    diff = table[s1] ^ table[s2]
                    assert diff == store[tv], ("a1 xor a2 != block t", n0, tv, zv)
                    checked += W
            # the full pipeline including reconstruction, for one random coin vector per block and two c
            for tv in range(N):
                zv = rng.getrandbits(N)
                lim = r if tv == N - 1 else W
                for cc in (lim - 1, rng.randrange(lim)):
                    s1, s2 = zv, zv ^ (1 << tv)
                    ivr = {ra1[p][0]: (table[s1] >> p) & 1 for p in range(W)}
                    ivr.update({ra2[p][0]: (table[s2] >> p) & 1 for p in range(W)})
                    ivr.update({rcw[j][0]: (cc >> j) & 1 for j in range(LOGW)})
                    ov, _ = rc.evaluate(ivr, [rout])
                    assert ov[0] == (x >> (tv * W + cc)) & 1, ("output", n0, tv, cc)
                    checked += 1
    return checked


def test_answer_symbolic():
    """For every query vector q in {0,1}^N, evaluate the answer circuit symbolically over the database: every wire
    is either a bit (a function of q only) or an XOR-linear form in the stored bits (a set of positions, plus a
    constant).  Checks that each server's answer is linear in x and that, for every t, every coin vector z and
    every database, a(z) XOR a(z XOR e_t) = block t at all w positions (as linear forms, i.e. for ALL databases)."""
    checked = 0
    for n0 in (W + 1, W + 18944, 2 * W, 2 * W + 1, 3 * W - 7, 4 * W - 1):
        N, r = blocks(n0)
        ac, aq, aout = build_answer(n0)
        forms = {}
        for qv in range(1 << N):
            val = {}
            for i, nd in enumerate(ac.nodes):
                k = nd[0]
                if k == "in":
                    val[i] = ("c", (qv >> aq.index((i, False))) & 1)
                elif k == "read":
                    offs = []
                    for (o, ng) in nd[2]:
                        assert val[o][0] == "c", "read address depends on the database"
                        offs.append(val[o][1] ^ ng)
                    addr = nd[1] + sum(bt << j for j, bt in enumerate(offs))
                    assert 0 <= addr < N, "read address out of range"
                    val[i] = ("read", addr)
                elif k == "rbit":
                    addr = val[nd[1]][1]
                    pos = addr * W + nd[2]
                    val[i] = ("l", frozenset([pos]) if pos < n0 else frozenset(), 0)
                else:
                    tt, (a, b) = nd[1], (val[nd[2]], val[nd[3]])
                    if a[0] == "c" and b[0] == "c":
                        val[i] = ("c", (tt >> (2 * a[1] + b[1])) & 1)
                    elif a[0] == "l" and b[0] == "l":
                        assert tt in (6, 9), "non-linear gate on two database-dependent wires"
                        val[i] = ("l", a[1] ^ b[1], a[2] ^ b[2] ^ (1 if tt == 9 else 0))
                    else:
                        cbit, lin, lin_first = (b[1], a, True) if a[0] == "l" else (a[1], b, False)
                        # restrict the table to the constant input: f(x) = table(x, c) or table(c, x)
                        f0 = (tt >> (2 * 0 + cbit)) & 1 if lin_first else (tt >> (2 * cbit + 0)) & 1
                        f1 = (tt >> (2 * 1 + cbit)) & 1 if lin_first else (tt >> (2 * cbit + 1)) & 1
                        if f0 == f1:
                            val[i] = ("c", f0)
                        else:
                            val[i] = ("l", lin[1], lin[2] ^ f0)
            out = []
            for (o, ng) in aout:
                v = val[o]
                assert v[0] == "l"
                out.append((v[1], v[2] ^ ng))
            forms[qv] = out
        for tv in range(N):
            for zv in range(1 << N):
                A, B = forms[zv], forms[zv ^ (1 << tv)]
                for p in range(W):
                    s_, c_ = A[p][0] ^ B[p][0], A[p][1] ^ B[p][1]
                    want = frozenset([tv * W + p]) if tv * W + p < n0 else frozenset()
                    assert s_ == want and c_ == 0, ("symbolic answer", n0, tv, zv, p)
                checked += W
    return checked


def small_case_test(verbose=False):
    rng = random.Random(20261230)
    total = 0
    total += test_query(verbose)
    total += test_reconstruct(rng)
    total += test_protocol(rng)
    # cross-check the closed forms used by point() at every listed size
    for p in native_points():
        N, r = blocks(p["n0"])
        assert p["servers"][0]["GA"] == (N - 1) + W * (N - 2) + 2 * r
        assert scores(p)["W"] == 2 * p["n0"] + N - 1
    return total


# ============================================================================ Yukon entrypoint
def _cdp1(p):
    s1, s2 = p["servers"]
    keys = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    return {
        "id": "tx%d" % p["n0"] if p["n0"] < 10 ** 9 else "tx1e%d" % (len(str(p["n0"])) - 1),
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
            print(p["n0"], {k: v for k, v in scores(p).items()})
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
        p = point(10 ** k)
        out = _cdp1(p)
        print(json.dumps({"mode": "size", "k": k, "count": 1, "pts": [out],
                          "scores": {kk: str(v) for kk, v in scores(p).items()}}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
