#!/usr/bin/env python3
"""Cost script: two-server cube PIR (CGKS d = 3, 2-server form) with storage exactly n0 (rules.md rev 6.4).

Standard library only, exact integers, deterministic.

  point(n0, al, be)    -> the cost theorem of proof.md section 0 (d1 = 2^al, d2 = 2^be, d3 = ceil(n0 / 2^(al+be)))
  native_points()      -> the declared native points (one per grid size 10^9 .. 10^24)
  small_case_test()    -> decoder, query, range selector and reconstruction circuits (counts, functions on every
                          valid input at small parameters, single-gate {0,1,a,~a,b,~b} replacement scans; the
                          reconstruction also on real protocol executions), answer circuits with several blocks
                          on random inputs, and term-by-term answer counts at the listed points
  test_answer()        -> answer circuit with read nodes, symbolically for ALL databases on every query vector,
                          protocol identity, replacement scan for the smallest shapes

stdin JSON entrypoint (Yukon initial runs):
  {"mode": "small_case_test", "k": 9}
  {"mode": "answer_symbolic", "k": 9}
  {"mode": "size", "k": K}             -> {"mode": "size", "k": K, "count": 1, "pts": [cdp1 point]}
"""
import random

W = 32768          # bits per block (4 KiB)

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



def kappa(d):
    """Low-part width of the range selector RSEL(d): ceil(bitlen(d - 1) / 2)."""
    return ((d - 1).bit_length() + 1) // 2


def RSEL(d):
    """Exact gate count of the range selector of proof.md section 4.4 on d >= 2 elements."""
    kap = kappa(d)
    G = -(-d // (1 << kap))
    return 2 * d + 2 * G - 3 + F((1 << kap) - 1) - (1 if d % (1 << kap) == 1 else 0)


def dims(n0, al, be):
    if al < 1 or be < 1:
        raise ValueError("needs al, be >= 1")
    if n0 <= 1 << (al + be):
        raise ValueError("needs n0 > 2^(al + be)")
    d1, d2 = 1 << al, 1 << be
    d3 = -(-n0 // (1 << (al + be)))
    V = -(-n0 // d1)                # rows (b, c) holding at least one stored bit
    N = -(-n0 // W)                 # blocks
    return d1, d2, d3, V, N


def GA_formula(n0, al, be):
    d1, d2, d3, V, N = dims(n0, al, be)
    return 4 * n0 + 4 * V - d1 - d2 - d3


def GQ_formula(n0, al, be):
    d1, d2, d3, V, N = dims(n0, al, be)
    return F(d1 - 1) + F(d2 - 1) + F(d3 - 1) + d1 + d2 + d3


def GR_formula(n0, al, be):
    d1, d2, d3, V, N = dims(n0, al, be)
    return d1 + d2 + d3 + RSEL(d1) + RSEL(d2) + RSEL(d3) + 2


def point(n0, al, be):
    d1, d2, d3, V, N = dims(n0, al, be)
    server = dict(S=n0, R=N, B=N, U=n0, GA=GA_formula(n0, al, be), GP=0, Cq=d1 + d2 + d3, Ca=d1 + d2 + d3)
    return dict(family="cube-cgks", variant="cube3-S=n", params=dict(n0=n0, al=al, be=be), n0=n0,
                servers=[dict(server), dict(server)], GQ=GQ_formula(n0, al, be), GR=GR_formula(n0, al, be),
                kc="perfect", kp="perfect")


def scores(p):
    s = p["servers"]
    return dict(W=max(W * x["R"] + x["GA"] for x in s), S=max(x["S"] for x in s),
                C=max(x["Cq"] + x["Ca"] for x in s), L=p["GQ"] + p["GR"],
                P=max(x["S"] + x["GP"] for x in s))


def params_for(k):
    """Listed parameters at n = 10^k: the (al, be) with be in {al, al + 1} minimising C = 2 (d1 + d2 + d3)."""
    n = 10 ** k
    best = None
    for al in range(1, 40):
        for be in (al, al + 1):
            if n <= 1 << (al + be):
                continue
            c = scores(point(n, al, be))["C"]
            if best is None or c < best[0]:
                best = (c, al, be)
    return best[1], best[2]


GRID_K = list(range(9, 25))


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(10 ** k, *params_for(k)) for k in GRID_K]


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



# ============================================================================ circuits of proof.md section 4
def build_query(n0, al, be):
    """Inputs: the l = al + be + bitlen(d3 - 1) index wires and d1 + d2 + d3 coins.
    Outputs: q1 = (z1, z2, z3) and q2 = (z1 + e_a, z2 + e_b, z3 + e_c)."""
    d1, d2, d3, V, N = dims(n0, al, be)
    h3 = (d3 - 1).bit_length()
    c = Circuit()
    idx = [c.input() for _ in range(al + be + h3)]
    z = [c.input() for _ in range(d1 + d2 + d3)]
    da = rdec(c, idx[:al], d1 - 1)
    db = rdec(c, idx[al:al + be], d2 - 1)
    dc = rdec(c, idx[al + be:], d3 - 1)
    d = da + db + dc
    q2 = [c.XOR(z[u], d[u]) for u in range(d1 + d2 + d3)]
    return c, idx, z, list(z), q2


def build_answer(n0, al, be, with_reads=True):
    """One server's answer circuit.  Input: the query (s1, s2, s3).  Reads every block at its constant address
    (with_reads=False replaces the read outputs by free inputs, for the replacement scan only; the gates are
    identical).  Output (P1, P2, P3)."""
    d1, d2, d3, V, N = dims(n0, al, be)
    c = Circuit()
    q = [c.input() for _ in range(d1 + d2 + d3)]
    s1, s2, s3 = q[:d1], q[d1:d1 + d2], q[d1 + d2:]
    if with_reads:
        blk = [c.read(k, [])[1] for k in range(N)]
        xw = lambda pos: blk[pos // W][pos % W]
        xin = None
    else:
        xin = [c.input() for _ in range(n0)]
        xw = lambda pos: xin[pos]
    # row rho = b + d2 * c holds positions d1 * rho + a, a < len_rho
    rowlen = [min(d1, n0 - d1 * rho) for rho in range(V)]
    U = []
    for rho in range(V):
        acc = None
        for a in range(rowlen[rho]):
            t = c.AND(s1[a], xw(d1 * rho + a))
            acc = t if acc is None else c.XOR(acc, t)
        U.append(acc)
    P2 = []
    for b in range(d2):
        acc = None
        for cc in range(d3):
            rho = b + d2 * cc
            if rho < V:
                t = c.AND(s3[cc], U[rho])
                acc = t if acc is None else c.XOR(acc, t)
        P2.append(acc)
    P3 = []
    for cc in range(d3):
        acc = None
        for b in range(d2):
            rho = b + d2 * cc
            if rho < V:
                t = c.AND(s2[b], U[rho])
                acc = t if acc is None else c.XOR(acc, t)
        P3.append(acc)
    m = [c.AND(s2[rho % d2], s3[rho // d2]) for rho in range(V)]
    P1 = []
    for a in range(d1):
        acc = None
        for rho in range(V):
            if a < rowlen[rho]:
                t = c.AND(m[rho], xw(d1 * rho + a))
                acc = t if acc is None else c.XOR(acc, t)
        P1.append(acc)
    return c, q, xin, P1 + P2 + P3


def build_rsel(c, y, bits):
    """Range selector RSEL(d): output y[v] for v in [0, d - 1] given on k = bitlen(d - 1) wires (LSB first)."""
    d = len(y)
    k = (d - 1).bit_length()
    assert len(bits) == k
    kap = kappa(d)
    G = -(-d // (1 << kap))
    B = rdec(c, bits[:kap], (1 << kap) - 1)
    level = []
    for g in range(G):
        acc = None
        size = min(1 << kap, d - (g << kap))
        if size == 1 and g > 0:
            # last group with a single element: when hi = G - 1 the only valid low value is 0, so the
            # group's inner value is y itself (no AND)
            level.append(y[g << kap])
            continue
        for l in range(size):
            t = c.AND(B[l], y[(g << kap) + l])
            acc = t if acc is None else c.XOR(acc, t)
        level.append(acc)
    j = kap
    while len(level) > 1:
        s = bits[j]
        nxt = [c.MUX(s, level[2 * u], level[2 * u + 1]) for u in range(len(level) // 2)]
        if len(level) % 2:
            nxt.append(level[-1])
        level = nxt
        j += 1
    return level[0]


def build_reconstruct(n0, al, be):
    d1, d2, d3, V, N = dims(n0, al, be)
    h3 = (d3 - 1).bit_length()
    c = Circuit()
    A1 = [c.input() for _ in range(d1 + d2 + d3)]
    A2 = [c.input() for _ in range(d1 + d2 + d3)]
    idx = [c.input() for _ in range(al + be + h3)]
    y = [c.XOR(A1[u], A2[u]) for u in range(d1 + d2 + d3)]
    o1 = build_rsel(c, y[:d1], idx[:al])
    o2 = build_rsel(c, y[d1:d1 + d2], idx[al:al + be])
    o3 = build_rsel(c, y[d1 + d2:], idx[al + be:])
    out = c.XOR(c.XOR(o1, o2), o3)
    return c, A1, A2, idx, out


# ============================================================================ small-case tests (rules section 8.5)
def _gate_eval(tt, a, b, mask):
    o = 0
    if tt & 1:
        o |= ~a & ~b
    if tt & 2:
        o |= ~a & b
    if tt & 4:
        o |= a & ~b
    if tt & 8:
        o |= a & b
    return o & mask


def scan_single_gate(c, cols, mask, outs):
    """Exhaustive single-gate replacement scan: for every gate reachable from outs and every replacement in
    {0, 1, a, ~a, b, ~b} (a, b its inputs), test whether all outputs are unchanged on every execution encoded
    in the columns.  Returns the list of removable (gate, replacement-index) pairs (must be empty)."""
    val = {}
    for i, nd in enumerate(c.nodes):
        if nd[0] == "in":
            val[i] = cols.get(i, 0)
        elif nd[0] == "g":
            val[i] = _gate_eval(nd[1], val[nd[2]], val[nd[3]], mask)
        else:
            raise AssertionError("scan circuits have no read nodes")
    base = [val[o] ^ (mask if ng else 0) for (o, ng) in outs]
    reach = c.reachable(outs)
    consumers = {}
    for i in sorted(reach):
        nd = c.nodes[i]
        if nd[0] == "g":
            consumers.setdefault(nd[2], []).append(i)
            consumers.setdefault(nd[3], []).append(i)
    found = []
    for g in sorted(v for v in reach if c.nodes[v][0] == "g"):
        nd = c.nodes[g]
        # descendants of g in topological (index) order
        desc, st = set(), [g]
        while st:
            u = st.pop()
            for v in consumers.get(u, ()):
                if v not in desc:
                    desc.add(v)
                    st.append(v)
        order = sorted(desc)
        reps = [0, mask, val[nd[2]], (~val[nd[2]]) & mask, val[nd[3]], (~val[nd[3]]) & mask]
        for ri, rep in enumerate(reps):
            v2 = {g: rep}
            get = lambda u: v2[u] if u in v2 else val[u]
            for u in order:
                ndu = c.nodes[u]
                v2[u] = _gate_eval(ndu[1], get(ndu[2]), get(ndu[3]), mask)
            if all((get(o) ^ (mask if ng else 0)) == bv for (o, ng), bv in zip(outs, base)):
                found.append((g, ri))
    return found


def _columns(input_lits, assignments):
    """assignments: list of tuples of bits (one per input literal) -> (cols, mask)."""
    E = len(assignments)
    mask = (1 << E) - 1
    cols = {}
    for j, lit in enumerate(input_lits):
        col = 0
        for e, asg in enumerate(assignments):
            if asg[j]:
                col |= 1 << e
        cols[lit[0]] = col
    return cols, mask


# small parameter sets (n0, al, be): (al, be) with al + be <= 5, d3 in {2, 3, 7}, full and partial last rows, and
# last rows with a single element.  QUERY_EXTRA adds d3 = 4..8 (decoder sizes 3..7) to the exhaustive query tests.
QUERY_EXTRA = [(13, 1, 1), (17, 1, 1), (21, 1, 1), (25, 1, 1), (29, 1, 1)]
SMALL = [(5, 1, 1), (7, 1, 1), (8, 1, 1), (9, 1, 1), (12, 1, 1), (9, 2, 1), (12, 2, 1), (17, 2, 1), (24, 2, 1),
         (9, 1, 2), (13, 1, 2), (17, 2, 2), (19, 2, 2), (32, 2, 2), (33, 3, 1), (40, 3, 1), (33, 1, 3), (41, 1, 3),
         (65, 3, 2), (70, 2, 3), (97, 2, 2)]


def _query_cols(n0, al, be, idx, z):
    d1, d2, d3, V, N = dims(n0, al, be)
    D = d1 + d2 + d3
    asg = [tuple((i >> j) & 1 for j in range(len(idx))) + tuple((zv >> u) & 1 for u in range(D))
           for i in range(n0) for zv in range(1 << D)]
    return asg, _columns(idx + z, asg)


def test_query():
    """Query circuit: count, function on every valid index and every coin vector, exhaustive replacement scan."""
    checked = 0
    for (n0, al, be) in SMALL + QUERY_EXTRA:
        c, idx, z, q1, q2 = build_query(n0, al, be)
        g, _ = c.count(q1 + q2)
        assert g == GQ_formula(n0, al, be), ("GQ", n0, al, be, g)
        d1, d2, d3, V, N = dims(n0, al, be)
        D = d1 + d2 + d3
        if n0 << D > 300000:
            continue
        asg, (cols, mask) = _query_cols(n0, al, be, idx, z)
        outv = c.evaluate_sliced(cols, q1 + q2, mask)
        exp = [0] * (2 * D)
        for e, a in enumerate(asg):
            i = sum(b << j for j, b in enumerate(a[:len(idx)]))
            zv = a[len(idx):]
            hot = (i % d1, d1 + (i >> al) % d2, d1 + d2 + (i >> (al + be)))
            for u in range(D):
                if zv[u]:
                    exp[u] |= 1 << e
                if zv[u] ^ (u in hot):
                    exp[D + u] |= 1 << e
        assert outv == exp, ("query function", n0, al, be)
        assert not scan_single_gate(c, cols, mask, q1 + q2), ("removable query gate", n0, al, be)
        checked += 2 * D * len(asg)
    return checked


def test_rdec():
    """Range decoder RDEC(M) alone: count = F(M) for every M < 3000 and at every decoder size used at the listed
    points; function on every valid input for M <= 1100; exhaustive replacement scan over all valid inputs (all
    M + 1 outputs observed) for M <= 130.  Covers every branch of rdec, including R = 0 with H = Ht."""
    checked = 0
    sizes = set(range(1, 3000))
    for p in native_points():
        d1, d2, d3, V, N = dims(p["n0"], p["params"]["al"], p["params"]["be"])
        for d in (d1, d2, d3):
            if d - 1 <= 5 * 10 ** 5:
                sizes.add(d - 1)
            sizes.add((1 << kappa(d)) - 1)
    for M in sorted(sizes):
        c = Circuit()
        k = M.bit_length()
        bits = [c.input() for _ in range(k)]
        outs = rdec(c, bits, M)
        assert len(outs) == M + 1
        assert c.count(outs)[0] == F(M), ("F", M)
        if M <= 1100:
            asg = [tuple((v >> j) & 1 for j in range(k)) for v in range(M + 1)]
            cols, mask = _columns(bits, asg)
            ov = c.evaluate_sliced(cols, outs, mask)
            assert ov == [1 << u for u in range(M + 1)], ("decoder function", M)
            if M <= 130:
                assert not scan_single_gate(c, cols, mask, outs), ("removable decoder gate", M)
            checked += (M + 1) ** 2
    return checked


def test_rsel():
    """Range selector: count for every d <= 1100 (and the listed sizes); function on every index and every unit
    vector for d <= 300 (the selector is XOR-linear in y for fixed index); exhaustive replacement scan over every
    y in {0,1}^d and every valid index for d <= 12."""
    checked = 0
    for d in list(range(2, 1101)) + [954, 1024]:
        cc = Circuit()
        k = (d - 1).bit_length()
        bits = [cc.input() for _ in range(k)]
        y = [cc.input() for _ in range(d)]
        out = build_rsel(cc, y, bits)
        g, _ = cc.count([out])
        assert g == RSEL(d), ("RSEL", d, g)
        if d <= 300 or d in (954, 1024):
            ones = (1 << d) - 1
            for v0 in range(0, d, 32):
                vs = list(range(v0, min(d, v0 + 32)))
                E = len(vs) * d
                mask = (1 << E) - 1
                cols = {}
                for j in range(k):
                    cols[bits[j][0]] = sum(ones << (e * d) for e, v in enumerate(vs) if (v >> j) & 1)
                rep = sum(1 << (e * d) for e in range(len(vs)))
                for u in range(d):
                    cols[y[u][0]] = rep << u
                o = cc.evaluate_sliced(cols, [out], mask)[0]
                assert o == sum(1 << (e * d + v) for e, v in enumerate(vs)), ("RSEL function", d)
                for u in range(d):
                    cols[y[u][0]] = 0
                assert cc.evaluate_sliced(cols, [out], mask)[0] == 0, ("RSEL constant term", d)
                checked += E
        if d <= 12:
            asg = [tuple((v >> j) & 1 for j in range(k)) + tuple((yv >> u) & 1 for u in range(d))
                   for v in range(d) for yv in range(1 << d)]
            cols, mask = _columns(bits + y, asg)
            assert not scan_single_gate(cc, cols, mask, [out]), ("removable selector gate", d)
            checked += len(asg)
    return checked


def _symbolic_answer(ac, aq, aout, qv, n0, N):
    """Evaluate the answer circuit for query vector qv with every wire a bit (query-determined) or an XOR-linear
    form over stored positions (bitmask int over positions, constant)."""
    val = {}
    qidx = {lit[0]: j for j, lit in enumerate(aq)}
    live = ac._live if hasattr(ac, "_live") else None
    if live is None:
        live = ac._live = sorted(ac.reachable(aout) | {lit[0] for lit in aq})
    for i in live:
        nd = ac.nodes[i]
        k = nd[0]
        if k == "in":
            val[i] = ("c", (qv >> qidx[i]) & 1)
        elif k == "read":
            offs = []
            for (o, ng) in nd[2]:
                assert val[o][0] == "c"
                offs.append(val[o][1] ^ ng)
            addr = nd[1] + sum(bt << j for j, bt in enumerate(offs))
            assert 0 <= addr < N, "read address out of range"
            val[i] = ("read", addr)
        elif k == "rbit":
            pos = val[nd[1]][1] * W + nd[2]
            val[i] = ("l", (1 << pos) if pos < n0 else 0, 0)
        else:
            tt, a, b = nd[1], val[nd[2]], val[nd[3]]
            if a[0] == "c" and b[0] == "c":
                val[i] = ("c", (tt >> (2 * a[1] + b[1])) & 1)
            elif a[0] == "l" and b[0] == "l":
                assert tt in (6, 9), "non-linear gate on two database-dependent wires"
                val[i] = ("l", a[1] ^ b[1], a[2] ^ b[2] ^ (1 if tt == 9 else 0))
            else:
                if a[0] == "l":
                    lin, cb = a, b[1]
                    f0, f1 = (tt >> (0 + cb)) & 1, (tt >> (2 + cb)) & 1
                else:
                    lin, cb = b, a[1]
                    f0, f1 = (tt >> (2 * cb)) & 1, (tt >> (2 * cb + 1)) & 1
                val[i] = ("c", f0) if f0 == f1 else ("l", lin[1], lin[2] ^ f0)
    out = []
    for (o, ng) in aout:
        v = val[o]
        out.append((v[1], v[2] ^ ng) if v[0] == "l" else (0, v[1] ^ ng))
    return out


def test_answer():
    """Answer circuit (with read nodes): counts; symbolic evaluation on every query vector proving, for ALL
    databases, P_c(S) XOR P_c(S + e) and the protocol identity of proof.md section 2; exhaustive replacement scan
    over every query and every database for the smallest shapes."""
    checked = 0
    for (n0, al, be) in SMALL:
        d1, d2, d3, V, N = dims(n0, al, be)
        D = d1 + d2 + d3
        ac, aq, _, aout = build_answer(n0, al, be, with_reads=True)
        g, rd = ac.count(aout)
        assert g == GA_formula(n0, al, be) and rd == N, ("GA", n0, al, be, g, rd)
        sc, sq, sx, sout = build_answer(n0, al, be, with_reads=False)
        assert sc.count(sout)[0] == g
        forms = {qv: _symbolic_answer(ac, aq, aout, qv, n0, N) for qv in range(1 << D)}
        for qv, out in forms.items():
            s1 = [(qv >> a) & 1 for a in range(d1)]
            s2 = [(qv >> (d1 + b)) & 1 for b in range(d2)]
            s3 = [(qv >> (d1 + d2 + cc)) & 1 for cc in range(d3)]
            pos = lambda a, b, cc: a + d1 * b + d1 * d2 * cc
            for a in range(d1):
                want = sum(1 << pos(a, b, cc) for b in range(d2) for cc in range(d3)
                           if s2[b] and s3[cc] and pos(a, b, cc) < n0)
                assert out[a] == (want, 0), ("P1 form", n0, al, be, qv, a)
            for b in range(d2):
                want = sum(1 << pos(a, b, cc) for a in range(d1) for cc in range(d3)
                           if s1[a] and s3[cc] and pos(a, b, cc) < n0)
                assert out[d1 + b] == (want, 0), ("P2 form", n0, al, be, qv, b)
            for cc in range(d3):
                want = sum(1 << pos(a, b, cc) for a in range(d1) for b in range(d2)
                           if s1[a] and s2[b] and pos(a, b, cc) < n0)
                assert out[d1 + d2 + cc] == (want, 0), ("P3 form", n0, al, be, qv, cc)
            checked += D
        # protocol identity for every index and every coin vector, for all databases (as linear forms)
        for i in (range(n0) if n0 << D <= 600000 else ()):
            ia, ib, ic = i % d1, (i >> al) % d2, i >> (al + be)
            hot = (1 << ia) | (1 << (d1 + ib)) | (1 << (d1 + d2 + ic))
            for zv in range(1 << D):
                A, B = forms[zv], forms[zv ^ hot]
                acc = 0
                for u in (ia, d1 + ib, d1 + d2 + ic):
                    acc = acc ^ A[u][0] ^ B[u][0]
                assert acc == 1 << i, ("protocol identity", n0, al, be, i, zv)
                checked += 1
        if D + n0 <= 16:
            asg = [tuple((qv >> u) & 1 for u in range(D)) + tuple((xv >> p) & 1 for p in range(n0))
                   for qv in range(1 << D) for xv in range(1 << n0)]
            cols, mask = _columns(sq + sx, asg)
            assert not scan_single_gate(sc, cols, mask, sout), ("removable answer gate", n0, al, be)
            checked += len(asg)
    return checked


def test_reconstruct():
    """Reconstruction circuit: count; exhaustive function and replacement scan over every answer pair and every
    valid index for the smallest shapes."""
    checked = 0
    for (n0, al, be) in SMALL:
        d1, d2, d3, V, N = dims(n0, al, be)
        D = d1 + d2 + d3
        rc, A1, A2, ridx, rout = build_reconstruct(n0, al, be)
        assert rc.count([rout])[0] == GR_formula(n0, al, be), ("GR", n0, al, be)
        if 2 * D > 14:
            continue
        asg = [tuple((av >> u) & 1 for u in range(2 * D)) + tuple((i >> j) & 1 for j in range(len(ridx)))
               for av in range(1 << (2 * D)) for i in range(n0)]
        cols, mask = _columns(A1 + A2 + ridx, asg)
        ov = rc.evaluate_sliced(cols, [rout], mask)[0]
        exp = 0
        for e, a in enumerate(asg):
            y = [a[u] ^ a[D + u] for u in range(D)]
            i = sum(b << j for j, b in enumerate(a[2 * D:]))
            if y[i % d1] ^ y[d1 + (i >> al) % d2] ^ y[d1 + d2 + (i >> (al + be))]:
                exp |= 1 << e
        assert ov == exp, ("reconstruct function", n0, al, be)
        assert not scan_single_gate(rc, cols, mask, [rout]), ("removable reconstruct gate", n0, al, be)
        checked += len(asg)
    return checked


def _answers_formula(n0, al, be, x, s1, s2, s3):
    """(P1, P2, P3) of proof.md section 1 computed directly (reference for the tests)."""
    d1, d2, d3, V, N = dims(n0, al, be)
    P1, P2, P3 = [0] * d1, [0] * d2, [0] * d3
    for pos in range(n0):
        if x[pos]:
            a, b, c3 = pos % d1, (pos // d1) % d2, pos // (d1 * d2)
            P1[a] ^= s2[b] & s3[c3]
            P2[b] ^= s1[a] & s3[c3]
            P3[c3] ^= s1[a] & s2[b]
    return P1 + P2 + P3


def test_reconstruct_real():
    """Reconstruction circuit on REAL protocol executions only (answers produced by the servers from a database,
    an index and coins): function (output = x_i) and replacement scan restricted to these executions.  Exhaustive
    over (x, i, z) when 2^n0 * n0 * 2^D <= 6 * 10^5, otherwise 20000 random executions (a sampled scan that finds
    every gate necessary is conclusive: the executions are valid)."""
    rng = random.Random(7)
    checked = 0
    for (n0, al, be) in SMALL:
        d1, d2, d3, V, N = dims(n0, al, be)
        D = d1 + d2 + d3
        if 2 * D > 40:
            continue
        rc, A1, A2, ridx, rout = build_reconstruct(n0, al, be)
        if (n0 << (n0 + D)) <= 6 * 10 ** 5:
            execs = [(xv, i, zv) for xv in range(1 << n0) for i in range(n0) for zv in range(1 << D)]
        else:
            execs = [(rng.getrandbits(n0), rng.randrange(n0), rng.getrandbits(D)) for _ in range(20000)]
        asg, exp = [], 0
        for e, (xv, i, zv) in enumerate(execs):
            x = [(xv >> p) & 1 for p in range(n0)]
            z = [(zv >> u) & 1 for u in range(D)]
            ia, ib, ic = i % d1, (i >> al) % d2, i >> (al + be)
            z2 = list(z)
            for u in (ia, d1 + ib, d1 + d2 + ic):
                z2[u] ^= 1
            P = _answers_formula(n0, al, be, x, z[:d1], z[d1:d1 + d2], z[d1 + d2:])
            Q = _answers_formula(n0, al, be, x, z2[:d1], z2[d1:d1 + d2], z2[d1 + d2:])
            asg.append(tuple(P) + tuple(Q) + tuple((i >> j) & 1 for j in range(len(ridx))))
            if x[i]:
                exp |= 1 << e
        cols, mask = _columns(A1 + A2 + ridx, asg)
        assert rc.evaluate_sliced(cols, [rout], mask)[0] == exp, ("protocol output", n0, al, be)
        assert not scan_single_gate(rc, cols, mask, [rout]), ("removable reconstruct gate (real)", n0, al, be)
        checked += len(asg)
    return checked


def test_answer_large():
    """Answer circuit with read nodes at sizes with several blocks (N >= 2): counts, and evaluation on random
    databases and queries against the formulas of proof.md section 1."""
    rng = random.Random(11)
    checked = 0
    for (n0, al, be) in [(2 * W + 5, 7, 6), (3 * W, 8, 8), (W + 1, 6, 9)]:
        d1, d2, d3, V, N = dims(n0, al, be)
        assert N >= 2
        ac, aq, _, aout = build_answer(n0, al, be, with_reads=True)
        g, rd = ac.count(aout)
        assert g == GA_formula(n0, al, be) and rd == N, ("GA large", n0, al, be, g, rd)
        D = d1 + d2 + d3
        for _ in range(2):
            xv = rng.getrandbits(n0)
            store = [(xv >> (k * W)) & ((1 << W) - 1) for k in range(N)]
            qv = [rng.getrandbits(1) for _ in range(D)]
            outs, addrs = ac.evaluate({aq[u][0]: qv[u] for u in range(D)}, aout, store)
            x = [(xv >> p) & 1 for p in range(n0)]
            assert outs == _answers_formula(n0, al, be, x, qv[:d1], qv[d1:d1 + d2], qv[d1 + d2:]), ("answer", n0)
            assert sorted(addrs.values()) == list(range(N))
            checked += D
    return checked


def test_listed_counts():
    # build the full query and reconstruction circuits of the scored 10^9 instance and count their gates
    al, be = params_for(9)
    n0 = 10 ** 9
    c, idx, z, q1, q2 = build_query(n0, al, be)
    assert c.count(q1 + q2)[0] == GQ_formula(n0, al, be)
    rc, A1, A2, ridx, rout = build_reconstruct(n0, al, be)
    assert rc.count([rout])[0] == GR_formula(n0, al, be)
    # the answer-circuit gate count summed term by term as in proof.md section 4.3 (row lengths, rows per b,
    # rows per c, rows per a), against the closed form, at the listed points k <= 12
    for p in native_points():
        n0, al, be = p["n0"], p["params"]["al"], p["params"]["be"]
        if n0 > 10 ** 12:
            continue
        d1, d2, d3, V, N = dims(n0, al, be)
        e_last = n0 - d1 * (V - 1)
        rows = (V - 1) * (2 * d1 - 1) + (2 * e_last - 1)
        p2 = sum(2 * (-(-(V - b) // d2)) - 1 for b in range(d2))
        p3 = sum(2 * (min(d2, V - d2 * c3)) - 1 for c3 in range(d3))
        p1 = sum(2 * (V if a < e_last else V - 1) - 1 for a in range(d1))
        assert rows + p2 + p3 + V + p1 == p["servers"][0]["GA"], ("GA direct", n0)
    return 1


def small_case_test(verbose=False):
    """Modes split for the 120 s limit: test_answer runs under mode answer_symbolic."""
    total = 0
    total += test_rdec()
    total += test_query()
    total += test_rsel()
    total += test_reconstruct()
    total += test_reconstruct_real()
    total += test_answer_large()
    total += test_listed_counts()
    return total


# ============================================================================ Yukon entrypoint
def _cdp1(p):
    s1, s2 = p["servers"]
    keys = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    return {
        "id": "cube1e%d_a%db%d" % (len(str(p["n0"])) - 1, p["params"]["al"], p["params"]["be"]),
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
            print(p["n0"], p["params"], scores(p))
        return
    req = json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        print(json.dumps({"mode": "small_case_test", "passed": True, "checked": checked}))
    elif mode == "answer_symbolic":
        checked = test_answer()
        print(json.dumps({"mode": "answer_symbolic", "passed": True, "checked": checked}))
    elif mode == "size":
        k = int(req["k"])
        p = point(10 ** k, *params_for(k))
        print(json.dumps({"mode": "size", "k": k, "count": 1, "pts": [_cdp1(p)],
                          "scores": {kk: str(v) for kk, v in scores(p).items()}}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
