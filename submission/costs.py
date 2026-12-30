#!/usr/bin/env python3
"""Cost script: split full download, a two-server PIR in which the servers store DIFFERENT halves of the database
(rules.md rev 6.4, sections 2-4: "the two structures may differ"; storage floor ceil(n/2), section 4.3).
Standard library only, exact integers, deterministic.

  sd_costs(n0)        -> per-server quantities and client counts of proof.md section 0, any integer n0 >= 2
  point(n0)           -> the cost theorem as a native point; scores(p) -> (W, S, C, L, P)
  native_points()     -> the declared native points n0 = 10^k, k = 9..24
  build_answer(n0, j) -> answer circuit of server j (read nodes only)
  build_reconstruct(n0) -> reconstruction circuit (range selector RSEL(n0) on the concatenated answers)
  client_test()       -> range decoder and range selector: counts, functions, exhaustive replacement scans
  small_case_test()   -> client_test() + protocol_test() (rules section 9 interface)
  protocol_test()     -> answer circuits with read nodes against the stored halves, reconstruction (count, function,
                         replacement scan over real executions), full protocol on random databases, counts at the
                         listed points

stdin JSON entrypoint (Yukon initial runs):
  {"mode": "client_test", "k": 9}
  {"mode": "protocol_test", "k": 9}     (also prints the listed point at 10^k, as mode size does)
  {"mode": "small_case_test", "k": 9}   (both of the above, about 17 s)
  {"mode": "size", "k": K}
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


# ============================================================================ the scheme (proof.md sections 0-4)
def _is_int(v):
    return type(v) is int


def halves(n0):
    """(h, S_1, S_2): server 2 stores x[0, h), server 1 stores x[h, n0), h = ceil(n0 / 2)."""
    if not _is_int(n0) or n0 < 2:
        raise ValueError("needs a Python int n0 >= 2")
    h = (n0 + 1) // 2
    return h, n0 - h, h


def server_costs(Sj):
    """Per-server quantities of a server that stores Sj bits and forwards all of them (proof.md section 4.2)."""
    R = -(-Sj // W)
    return dict(S=Sj, R=R, B=R, U=Sj, GA=0, GP=0, Cq=0, Ca=Sj)


def GQ_formula(n0):
    halves(n0)
    return 0


def GR_formula(n0):
    halves(n0)
    return RSEL(n0)


def sd_costs(n0):
    """The cost theorem of proof.md section 0 for any integer n0 >= 2: (server 1, server 2, G_Q, G_R)."""
    h, S1, S2 = halves(n0)
    return server_costs(S1), server_costs(S2), GQ_formula(n0), GR_formula(n0)


def point(n0):
    s1, s2, gq, gr = sd_costs(n0)
    return dict(family="split-download", variant="sd", params=dict(n0=n0), n0=n0, servers=[s1, s2], GQ=gq, GR=gr,
                kc="perfect", kp="perfect")


def scores(p):
    s = p["servers"]
    return dict(W=max(W * x["R"] + x["GA"] for x in s), S=max(x["S"] for x in s),
                C=max(x["Cq"] + x["Ca"] for x in s), L=p["GQ"] + p["GR"],
                P=max(x["S"] + x["GP"] for x in s))


GRID_K = list(range(9, 25))


def native_points():
    return [point(10 ** k) for k in GRID_K]


def stored_structures(n0, x):
    """DS_1 = x[h, n0) and DS_2 = x[0, h) as lists of w-bit blocks (bit p of block t = position t w + p); x is an
    int whose bit u is x_u.  Positions at or beyond S_j in the last block are not stored (they read as 0)."""
    h, S1, S2 = halves(n0)
    ds = {1: x >> h, 2: x & ((1 << h) - 1)}
    out = {}
    for j, Sj in ((1, S1), (2, S2)):
        R = -(-Sj // W)
        out[j] = [(ds[j] >> (t * W)) & ((1 << W) - 1) for t in range(R)]
    return out


def build_answer(n0, j):
    """Answer circuit of server j: read nodes at the constant addresses 0, ..., R_j - 1 (empty offset); the answer
    is the first S_j output wires of the reads, in order.  No gates."""
    h, S1, S2 = halves(n0)
    Sj = S1 if j == 1 else S2
    c = Circuit()
    ans = []
    for t in range(-(-Sj // W)):
        _, outs = c.read(t, [])
        ans += outs[:min(W, Sj - t * W)]
    assert len(ans) == Sj
    return c, ans


def build_reconstruct(n0):
    """Inputs a_1 (S_1 wires), a_2 (S_2 wires) and the index on l = bitlen(n0 - 1) wires (LSB first).
    y = a_2 || a_1 (wiring), output RSEL(n0)(y, i)."""
    h, S1, S2 = halves(n0)
    c = Circuit()
    a1 = [c.input() for _ in range(S1)]
    a2 = [c.input() for _ in range(S2)]
    idx = [c.input() for _ in range((n0 - 1).bit_length())]
    out = build_rsel(c, a2 + a1, idx)
    return c, a1, a2, idx, out


# ============================================================================ tests (proof.md section 4.4)
def test_rdec():
    """RDEC(M): count = F(M) for every M < 3000 and every low-decoder size 2^kappa(n0) - 1 <= 5 * 10^5 used at
    the listed points; function on every valid input for M <= 1100; exhaustive replacement scan for M <= 130."""
    checked = 0
    sizes = set(range(1, 3000))
    for k in GRID_K:
        M = (1 << kappa(10 ** k)) - 1
        if M <= 5 * 10 ** 5:
            sizes.add(M)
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
    """RSEL(d): count for every d <= 1100; function on every index and every unit vector for d <= 300 (the output
    is XOR-linear in y for a fixed index); exhaustive replacement scan over every y and every valid index for
    d <= 12."""
    checked = 0
    for d in range(2, 1101):
        cc = Circuit()
        k = (d - 1).bit_length()
        bits = [cc.input() for _ in range(k)]
        y = [cc.input() for _ in range(d)]
        out = build_rsel(cc, y, bits)
        assert cc.count([out])[0] == RSEL(d), ("RSEL", d)
        if d <= 300:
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


SMALL_N0 = list(range(2, 41)) + [64, 65, 100, 257, 1000, 1025, 4097]
BLOCK_N0 = [W, W + 1, 2 * W, 2 * W + 1, 3 * W + 5, 4 * W - 1]


def test_answer():
    """Answer circuits with read nodes: gate count 0, read count R_j, addresses in range, outputs = the stored
    half, for small n0 and for n0 spanning several blocks (full and partial last blocks), on random databases."""
    rnd = random.Random(1)
    checked = 0
    for n0 in SMALL_N0 + BLOCK_N0:
        h, S1, S2 = halves(n0)
        s1, s2, _, _ = sd_costs(n0)
        for j, sc, Sj, lo in ((1, s1, S1, h), (2, s2, S2, 0)):
            c, ans = build_answer(n0, j)
            assert c.count(ans) == (sc["GA"], sc["R"]), ("answer counts", n0, j)
            reads = [nd for nd in c.nodes if nd[0] == "read"]
            assert sorted(nd[1] for nd in reads) == list(range(sc["R"])) and all(nd[2] == () for nd in reads)
            for _ in range(3):
                x = rnd.getrandbits(n0)
                ds = stored_structures(n0, x)
                out, addrs = c.evaluate({}, ans, ds[j])
                assert all(0 <= a < -(-Sj // W) for a in addrs.values())
                assert out == [(x >> (lo + u)) & 1 for u in range(Sj)], ("answer function", n0, j)
                checked += Sj
    return checked


def _fixed_answer_cols(a1, a2, idx, answers, idxs):
    """Bit-sliced columns for executions e with answers[e] = (A1, A2) (ints, bit u = wire u) and index idxs[e]."""
    E = len(idxs)
    mask = (1 << E) - 1
    cols = {}
    same = all(a == answers[0] for a in answers)
    for wires, sel in ((a1, 0), (a2, 1)):
        for u, lit in enumerate(wires):
            if same:
                cols[lit[0]] = mask if (answers[0][sel] >> u) & 1 else 0
            else:
                cols[lit[0]] = sum(1 << e for e in range(E) if (answers[e][sel] >> u) & 1)
    for j, lit in enumerate(idx):
        cols[lit[0]] = sum(1 << e for e, i in enumerate(idxs) if (i >> j) & 1)
    return cols, mask


def test_reconstruct():
    """Reconstruction: count = RSEL(n0); function on every index for random databases; for n0 <= 12 the function
    and the exhaustive single-gate replacement scan over EVERY protocol execution (every database x and every
    index i: the answers are a_1 = x[h, n0), a_2 = x[0, h), so the executions are all pairs (y, i))."""
    rnd = random.Random(2)
    checked = 0
    for n0 in SMALL_N0:
        h, S1, S2 = halves(n0)
        c, a1, a2, idx, out = build_reconstruct(n0)
        assert c.count([out])[0] == GR_formula(n0), ("GR", n0)
        k = len(idx)
        if n0 <= 12:
            asg = []
            for x in range(1 << n0):
                for i in range(n0):
                    asg.append(tuple((x >> (h + u)) & 1 for u in range(S1)) + tuple((x >> u) & 1 for u in range(S2))
                               + tuple((i >> j) & 1 for j in range(k)))
            cols, mask = _columns(a1 + a2 + idx, asg)
            o = c.evaluate_sliced(cols, [out], mask)[0]
            exp = sum(1 << e for e, x_i in enumerate((x >> i) & 1 for x in range(1 << n0) for i in range(n0)) if x_i)
            assert o == exp, ("reconstruct function", n0)
            assert not scan_single_gate(c, cols, mask, [out]), ("removable reconstruction gate", n0)
            checked += len(asg)
        else:
            for _ in range(4):
                x = rnd.getrandbits(n0)
                cols, mask = _fixed_answer_cols(a1, a2, idx, [(x >> h, x & ((1 << h) - 1))] * n0, list(range(n0)))
                o = c.evaluate_sliced(cols, [out], mask)[0]
                assert o == sum(1 << i for i in range(n0) if (x >> i) & 1), ("reconstruct function", n0)
                checked += n0
    return checked


def test_protocol():
    """Full protocol (answers with read nodes, then reconstruction) on random databases and every index, for
    n0 spanning one to four blocks per server."""
    rnd = random.Random(3)
    checked = 0
    for n0 in [5, 33, 1000, 2 * W + 1, 4 * W - 1]:
        h, S1, S2 = halves(n0)
        c1, ans1 = build_answer(n0, 1)
        c2, ans2 = build_answer(n0, 2)
        cr, a1, a2, idx, out = build_reconstruct(n0)
        k = len(idx)
        x = rnd.getrandbits(n0)
        ds = stored_structures(n0, x)
        v1, _ = c1.evaluate({}, ans1, ds[1])
        v2, _ = c2.evaluate({}, ans2, ds[2])
        idxs = list(range(n0)) if n0 <= 1000 else rnd.sample(range(n0), 300) + [0, h - 1, h, n0 - 1]
        A1 = sum(b << u for u, b in enumerate(v1))
        A2 = sum(b << u for u, b in enumerate(v2))
        cols, mask = _fixed_answer_cols(a1, a2, idx, [(A1, A2)] * len(idxs), idxs)
        o = cr.evaluate_sliced(cols, [out], mask)[0]
        assert o == sum(1 << e for e, i in enumerate(idxs) if (x >> i) & 1), ("protocol", n0)
        checked += len(idxs)
    return checked


def test_listed():
    """Counts at the listed points: R_j = ceil(S_j / w) recomputed as the number of blocks of the stored half,
    S_1 + S_2 = n0, S = ceil(n0 / 2) (= the storage floor of rules 4.3 at n = n0), RSEL(n0) recomputed group by
    group from proof.md section 4.4, and the reconstruction circuit built and counted at n0 = 2^16 + 3 and
    n0 = 100,000 (the same builder as at the listed points)."""
    checked = 0
    for p in native_points():
        n0 = p["n0"]
        s1, s2 = p["servers"]
        assert s1["S"] + s2["S"] == n0 and max(s1["S"], s2["S"]) == -(-n0 // 2)
        for s in (s1, s2):
            assert (s["R"] - 1) * W < s["S"] <= s["R"] * W and s["B"] == s["R"] and s["U"] == s["S"]
            assert s["GA"] == s["GP"] == s["Cq"] == 0 and s["Ca"] == s["S"]
        lam = kappa(n0)
        G = -(-n0 // (1 << lam))
        e = n0 - (G - 1) * (1 << lam)
        assert 1 <= e <= 1 << lam
        inner = (G - 1) * (2 * (1 << lam) - 1) + (2 * e - 1 if e > 1 else 0)   # G - 1 full groups, then the last
        assert inner == 2 * n0 - G - (1 if n0 % (1 << lam) == 1 else 0)
        assert p["GR"] == F((1 << lam) - 1) + inner + 3 * (G - 1) and p["GQ"] == 0
        checked += 1
    for n0 in (2 ** 16 + 3, 100000):
        c, a1, a2, idx, out = build_reconstruct(n0)
        assert c.count([out])[0] == RSEL(n0)
        checked += 1
    return checked


def client_test():
    return test_rdec() + test_rsel()


def protocol_test():
    return test_answer() + test_reconstruct() + test_protocol() + test_listed()


def small_case_test():
    """All small-case tests of proof.md section 4.5 (rules section 9 interface): client_test + protocol_test."""
    return client_test() + protocol_test()


def _cdp1(p, k=9):
    s1, s2 = p["servers"]
    keys = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    return {"id": "sd_1e%d" % k, "n0": str(p["n0"]),
            "s1": [str(s1[f]) for f in keys], "s2": [str(s2[f]) for f in keys],
            "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p"}


def _yukon_entrypoint():
    import json
    import sys
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 9}
    mode = req.get("mode")
    if mode == "client_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": client_test()}))
    elif mode == "protocol_test":
        checked = protocol_test()
        k = int(req.get("k", 9))
        p = point(10 ** k)
        print(json.dumps({"mode": mode, "passed": True, "checked": checked, "k": k, "pts": [_cdp1(p, k)],
                          "headline_scores": {kk: str(v) for kk, v in scores(p).items()}}))
    elif mode == "small_case_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": small_case_test()}))
    elif mode == "size":
        k = int(req["k"])
        p = point(10 ** k)
        print(json.dumps({"mode": "size", "k": k, "count": 1, "pts": [_cdp1(p, k)],
                          "headline_scores": {kk: str(v) for kk, v in scores(p).items()}}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
