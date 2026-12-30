#!/usr/bin/env python3
"""Cost script: two-server finite-difference PIR (odd degree D, one 4 KiB record per evaluation point) at SMALL
dimensions m, whose native points serve the grid sizes through copies (rules 5.2), rules.md rev 6.4.
Standard library only, exact integers, deterministic.

  fd_costs(m, D)        -> per-server quantities and client counts of proof.md section 0 (any integers m, D with
                           D odd, 3 <= D <= m/2)
  point(m, D)           -> the cost theorem as a native point (n0 = w C(m, D)); scores(p) -> (W, S, C, L, P)
  native_points()       -> the declared native points; nominations() -> the nominated direct sums
  build_query / build_answer / build_preprocess / build_reconstruct (m, D, w) -> the circuits of proof.md section 4
  client_test()         -> decoder, selector, query and reconstruction circuits: counts, functions, replacement scans
  server_test()         -> preprocessing (exact XOR-linear form of every stored bit, counts), answer circuits with read
                           nodes, full protocol on random databases, counts at the listed points
  query_listed_test()   -> at every listed point: G_Q built and counted, wire distinctness, decoder replacement scan
  small_case_test()     -> client_test() + query_listed_test() + server_test()

stdin JSON entrypoint (Yukon initial runs):
  {"mode": "client_test", "k": 9}
  {"mode": "query_listed_test", "k": 9}
  {"mode": "server_test", "k": 9}      (also prints the listed points and nominations at 10^k)
  {"mode": "small_case_test", "k": 9}
  {"mode": "size", "k": K}
"""
import random
from hashlib import blake2b as _blake2b
from math import comb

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

    def NOT(self, a):
        """A standalone NOT gate (cost 1).  Used only for wires that feed read addresses directly (rules 5, kind 3:
        such a negation cannot be absorbed into a consuming two-input gate)."""
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(("not", a))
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
            elif nd[0] == "not":
                stack.append(nd[1][0])
            elif nd[0] == "rbit":
                stack.append(nd[1])
            elif nd[0] == "read":
                stack += [o[0] for o in nd[2]]
        return seen

    def count(self, out_lits):
        """(gates, read nodes) reachable from the outputs."""
        seen = self.reachable(out_lits)
        g = sum(1 for v in seen if self.nodes[v][0] in ("g", "not"))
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
            elif k == "not":
                val[i] = 1 ^ val[nd[1][0]] ^ nd[1][1]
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


# ============================================================================ parameters and closed forms (section 0)
def _is_int(v):
    return type(v) is int


def check_params(m, D):
    if not (_is_int(m) and _is_int(D)):
        raise ValueError("m and D must be Python ints")
    if D % 2 == 0 or D < 3 or 2 * D > m:
        raise ValueError("needs D odd, 3 <= D <= m/2")
    return (D - 1) // 2


def V(m, r):
    return sum(comb(m, s) for s in range(r + 1))


def Z(m, D):
    """Preprocessing gates per position (proof.md section 4.1): at step p, y with y_p = 1, upper weight t (p and
    t - 1 of the m - p - 1 coordinates above p) and lower weight a (of the p coordinates below p) is a gate iff
    t <= D and a >= D - t + 1."""
    tot = 0
    for p in range(m):
        for t in range(1, D + 1):
            up = comb(m - p - 1, t - 1)
            if up:
                tot += up * sum(comb(p, a) for a in range(D - t + 1, p + 1))
    return tot


def GQ_formula(m, D):
    return F(comb(m, D) - 1) + D * comb(m, D)


def GR_formula(m, D, w=W):
    r = check_params(m, D)
    return sum(comb(m, s) for s in range(2, r + 1)) + w * (3 * V(m, r) - 2) + RSEL(w)


def fd_costs(m, D, w=W):
    """(server, G_Q, G_R) of proof.md section 0; both servers are identical."""
    r = check_params(m, D)
    v = V(m, r)
    s = dict(S=w * (1 << m), R=v, B=v, U=w * v, GA=m, GP=w * Z(m, D), Cq=m, Ca=w * v)
    return s, GQ_formula(m, D), GR_formula(m, D, w)


def point(m, D):
    s, gq, gr = fd_costs(m, D)
    return dict(id="fd_m%d_D%d" % (m, D), family="finite-differences", variant="fd-small-m", params=dict(m=m, D=D), n0=W * comb(m, D),
                servers=[dict(s), dict(s)], GQ=gq, GR=gr, kc="perfect", kp="perfect")


def scores(p):
    s = p["servers"]
    return dict(W=max(W * x["R"] + x["GA"] for x in s), S=max(x["S"] for x in s),
                C=max(x["Cq"] + x["Ca"] for x in s), L=p["GQ"] + p["GR"],
                P=max(x["S"] + x["GP"] for x in s))


LISTED = [(m, 3) for m in (7, 8, 11, 12, 13, 14)] + [(m, 5) for m in range(10, 21)] + [(23, 5)]


def native_points():
    return [point(m, D) for (m, D) in LISTED]


# ============================================================================ combinatorics of the scheme (section 1)
def subsets_colex(m, D):
    """All D-subsets of [m] (sorted tuples) in colex order; list index = rank = sum_t C(c_t, t)."""
    from itertools import combinations
    L = sorted(combinations(range(m), D), key=lambda T: tuple(reversed(T)))
    for s, T in enumerate(L):
        assert sum(comb(c, t + 1) for t, c in enumerate(T)) == s
    return L


def E_list(m, r):
    """The read sets E (|E| <= r) in the public order: by size, then lexicographically."""
    from itertools import combinations
    return [E for s in range(r + 1) for E in combinations(range(m), s)]


def chain_order(m, D, subs):
    """For each coordinate p, the ranks of the D-subsets containing p, in chain order: first the starting pair
    (the two smallest-rank subsets with minimum p if p <= m - D - 1, else the two smallest-rank subsets with
    maximum p), then all other ranks containing p in increasing order (proof.md section 4.3)."""
    out = []
    for p in range(m):
        ranks = [s for s, T in enumerate(subs) if p in T]
        if p <= m - D - 1:
            start = [s for s in ranks if subs[s][0] == p][:2]
        else:
            start = [s for s in ranks if subs[s][-1] == p][:2]
        assert len(start) == 2
        out.append(start + [s for s in ranks if s not in start])
    return out


# ============================================================================ circuits (section 4)
def build_query(m, D, w=W):
    """Inputs: l = log2(w) + bitlen(C(m, D) - 1) index wires (copy c = low log2(w) bits, rank s = the rest) and m
    coins z.  Outputs q1 = z, q2 = z XOR v, and the client state v = 1_S."""
    check_params(m, D)
    b = w.bit_length() - 1
    C = comb(m, D)
    subs = subsets_colex(m, D)
    c = Circuit()
    idx = [c.input() for _ in range(b + (C - 1).bit_length())]
    z = [c.input() for _ in range(m)]
    u = rdec(c, idx[b:], C - 1)
    v = []
    for p, order in enumerate(chain_order(m, D, subs)):
        acc = c.XOR(u[order[0]], u[order[1]])
        for s in order[2:]:
            acc = c.XOR(acc, u[s])
        v.append(acc)
    q2 = [c.XOR(z[p], v[p]) for p in range(m)]
    return c, idx, z, list(z), q2, v


def build_answer(m, D, w=W):
    """Server j on q (m wires): one NOT per coordinate, then V(m, r) reads at base 0 with offset q XOR 1_E (bit p of
    the offset = coordinate p), E in E_list order.  The answer is the concatenation of the reads."""
    r = check_params(m, D)
    c = Circuit()
    q = [c.input() for _ in range(m)]
    nq = [c.NOT(q[p]) for p in range(m)]
    ans = []
    for E in E_list(m, r):
        off = [nq[p] if p in E else q[p] for p in range(m)]
        _, outs = c.read(0, off, w)
        ans += outs
    return c, q, ans


def build_preprocess(m, D):
    """One position (copy) of the preprocessing: inputs a_T (T in colex order); subset zeta transform over the m
    coordinates, charging a gate only when both inputs are non-constant.  Returns (circuit, inputs, out) with
    out[y] the literal of f(y), or None when f(y) is the constant 0."""
    check_params(m, D)
    subs = subsets_colex(m, D)
    c = Circuit()
    a = [c.input() for _ in subs]
    Fv = [None] * (1 << m)
    for s, T in enumerate(subs):
        Fv[sum(1 << p for p in T)] = a[s]
    for p in range(m):
        bit = 1 << p
        for y in range(1 << m):
            if y & bit:
                x0, x1 = Fv[y], Fv[y ^ bit]
                if x0 is not None and x1 is not None:
                    Fv[y] = c.XOR(x0, x1)
                elif x0 is None:
                    Fv[y] = x1
    return c, a, Fv


def build_reconstruct(m, D, w=W):
    """Inputs: answers A1, A2 (V(m, r) blocks of w wires each, E_list order), the client state v (m wires) and the
    copy number c (log2(w) wires).  pi_E = [E subset of S]; t_E = A1_E XOR A2_E; acc = t_0 XOR (XOR over E != 0 of
    pi_E AND t_E), position by position; output RSEL(w)(acc, c)."""
    r = check_params(m, D)
    b = w.bit_length() - 1
    Es = E_list(m, r)
    c = Circuit()
    A1 = [[c.input() for _ in range(w)] for _ in Es]
    A2 = [[c.input() for _ in range(w)] for _ in Es]
    v = [c.input() for _ in range(m)]
    cb = [c.input() for _ in range(b)]
    pi = {}
    for E in Es:
        if len(E) == 1:
            pi[E] = v[E[0]]
        elif len(E) >= 2:
            pi[E] = c.AND(pi[E[:-1]], v[E[-1]])
    acc = None
    for k, E in enumerate(Es):
        t = [c.XOR(A1[k][p], A2[k][p]) for p in range(w)]
        if k == 0:
            acc = t
        else:
            acc = [c.XOR(acc[p], c.AND(pi[E], t[p])) for p in range(w)]
    out = build_rsel(c, acc, cb)
    return c, A1, A2, v, cb, out


# ============================================================================ reference semantics
def f_eval(m, D, coeffs, y):
    """f(y) = XOR over D-subsets T of supp(y) of a_T, for one copy; coeffs: dict T -> bit."""
    return sum(bit for T, bit in coeffs.items() if all((y >> p) & 1 for p in T)) & 1


def stored_blocks(m, D, w, x):
    """DS_j: block int(y) holds f_c(y) at bit c, c in [w]; x: int, bit w*rank(T) + c is a^c_T."""
    subs = subsets_colex(m, D)
    blocks = []
    for y in range(1 << m):
        blk = 0
        inside = [s for s, T in enumerate(subs) if all((y >> p) & 1 for p in T)]
        for cc in range(w):
            bit = 0
            for s in inside:
                bit ^= (x >> (w * s + cc)) & 1
            blk |= bit << cc
        blocks.append(blk)
    return blocks


# ============================================================================ nominated direct sums (section 6)
SIGMAS = (4, 16, 64)
GRID_K = list(range(9, 25))


def point_id(m, D):
    return "fd_m%d_D%d" % (m, D)


def _sum_costs(px, a, py, b):
    """Per-server S and W of the direct sum (X, a, Y, b) by rules 5.3 (FD structures are block-aligned)."""
    sx, sy = px["servers"][0], py["servers"][0]
    return a * sx["S"] + b * sy["S"], a * (W * sx["R"] + sx["GA"]) + b * (W * sy["R"] + sy["GA"])


def _best_sum(n, sigma, pts):
    """Deterministic search: for each ordered pair (X, Y) of distinct listed points, with b(a) = max(1,
    ceil((n - a n_X) / n_Y)), take the largest a in [1, ceil(n / n_X)] with S <= sigma n found by binary search (when
    X has the lower W per data bit) or a = 1 (otherwise), then the best feasible a within 3 of it; return the
    feasible sum with the least (W, S, X, Y) or None."""
    best = None
    for X in pts:
        for Y in pts:
            if X is Y:
                continue
            nx, ny = X["n0"], Y["n0"]
            A = -(-n // nx)
            bof = lambda a: max(1, -(-(n - a * nx) // ny))
            feas = lambda a: _sum_costs(X, a, Y, bof(a))[0] <= sigma * n
            wx = (W * X["servers"][0]["R"] + m_ga(X)) * ny
            wy = (W * Y["servers"][0]["R"] + m_ga(Y)) * nx
            if wx < wy:
                if not feas(1):
                    continue
                lo, hi = 1, A
                while lo < hi:
                    mid = (lo + hi + 1) // 2
                    if feas(mid):
                        lo = mid
                    else:
                        hi = mid - 1
                a0 = lo
            else:
                a0 = 1
            for a in range(max(1, a0 - 3), min(A, a0 + 3) + 1):
                b = bof(a)
                S, Wv = _sum_costs(X, a, Y, b)
                if S <= sigma * n:
                    key = (Wv, S, point_id(**X["params"]), point_id(**Y["params"]))
                    if best is None or key < best[0]:
                        best = (key, X, a, Y, b)
    return best


def m_ga(p):
    return p["servers"][0]["GA"]


def nominations_detail(k):
    """The nominated direct sums at n = 10^k, with their budget sigma and per-server S and W: for each sigma in (4, 16, 64), the sum found by _best_sum, when it
    has lower W than every single native point's copies within the same budget (at most 3 per grid size)."""
    n = 10 ** k
    pts = native_points()
    out = []
    for sigma in SIGMAS:
        found = _best_sum(n, sigma, pts)
        if found is None:
            continue
        key, X, a, Y, b = found
        single = None
        for p in pts:
            kk = -(-n // p["n0"]) if p["n0"] < n else 1
            S = kk * p["servers"][0]["S"]
            Wv = kk * (W * p["servers"][0]["R"] + m_ga(p))
            if S <= sigma * n and (single is None or Wv < single):
                single = Wv
        if single is None or key[0] < single:
            nom = dict(n=n, X=point_id(**X["params"]), a=a, Y=point_id(**Y["params"]), b=b, sigma=sigma,
                       S=key[1], W=key[0])
            if all((o["X"], o["a"], o["Y"], o["b"]) != (nom["X"], a, nom["Y"], b) for o in out):
                out.append(nom)
    return out



def nominations(k):
    """The nominated direct sums at n = 10^k in the rules' format {n, X, a, Y, b} (X, Y are native point ids)."""
    return [{f: o[f] for f in ("n", "X", "a", "Y", "b")} for o in nominations_detail(k)]


# ============================================================================ tests (proof.md section 4.6)
def test_rdec():
    """RDEC(M): count = F(M) for every M < 3000 and every decoder size used at the listed points (C(m, D) - 1 in
    the query, 255 in RSEL(w)); function on every valid input for M <= 1100; exhaustive replacement scan for
    M <= 130."""
    checked = 0
    sizes = set(range(1, 3000)) | set(comb(m, D) - 1 for (m, D) in LISTED) | {(1 << kappa(W)) - 1}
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


def _query_sets(m, D, w=W):
    """Bit-sliced evaluation of the query circuit's rank part over every rank s in [0, C(m, D)) (copy bits and coins
    0): returns (circuit, values: node -> int column over s, v literals)."""
    c, idx, z, q1, q2, v = build_query(m, D, w)
    b = w.bit_length() - 1
    C = comb(m, D)
    mask = (1 << C) - 1
    cols = {}
    for j, lit in enumerate(idx[b:]):
        cols[lit[0]] = sum(1 << s for s in range(C) if (s >> j) & 1)
    val = {}
    for i, nd in enumerate(c.nodes):
        if nd[0] == "in":
            val[i] = cols.get(i, 0)
        elif nd[0] == "g":
            val[i] = _gate_eval(nd[1], val[nd[2]], val[nd[3]], mask)
    return c, idx[b:], val, v, mask


def _rank_cols(lits, lo, hi):
    """Bit-sliced columns of the rank wires over the ranks s in [lo, hi) (bit s - lo of a column is the wire's value
    at rank s)."""
    return {lit[0]: sum(1 << (s - lo) for s in range(lo, hi) if (s >> j) & 1) for j, lit in enumerate(lits)}


def test_query_wires(m, D, chunk=2048):
    """At (m, D): v_p = [p in S] for every rank; every gate of the rank part is non-constant and differs from every
    other wire of the circuit (input literals included) and from the negation of every other wire, as a function
    of the rank (the coins enter only through the final XORs q2 = z XOR v, which are separated by z).  The circuit
    is evaluated over all ranks in chunks of `chunk` ranks; each wire keeps a running BLAKE2b digest of its column and of
    the complement of its column, so equal functions always give equal digests (a digest collision of distinct
    functions could only make the check fail, never pass)."""
    c, idx, z, q1, q2, v = build_query(m, D, 2)
    sb = idx[1:]
    C = comb(m, D)
    subs = subsets_colex(m, D)
    zin = set(lit[0] for lit in z)
    coin = set(i for i, nd in enumerate(c.nodes) if nd[0] == "g" and (nd[2] in zin or nd[3] in zin))
    gates = [i for i, nd in enumerate(c.nodes) if nd[0] == "g" and i not in coin]
    wires = [lit[0] for lit in sb] + gates
    dig = dict.fromkeys(wires, b"")
    cdig = dict.fromkeys(wires, b"")
    one, zero = set(), set()
    for lo in range(0, C, chunk):
        hi = min(C, lo + chunk)
        mask = (1 << (hi - lo)) - 1
        val = _rank_cols(sb, lo, hi)
        for i in gates:
            nd = c.nodes[i]
            val[i] = _gate_eval(nd[1], val.get(nd[2], 0), val.get(nd[3], 0), mask)
        for p in range(m):
            assert val[v[p][0]] == sum(1 << (s - lo) for s in range(lo, hi) if p in subs[s]), ("v", m, D, p)
        nb = (hi - lo + 7) // 8
        for i in wires:
            x = val[i]
            dig[i] = _blake2b(dig[i] + x.to_bytes(nb, "little"), digest_size=16).digest()
            cdig[i] = _blake2b(cdig[i] + (x ^ mask).to_bytes(nb, "little"), digest_size=16).digest()
            if x:
                one.add(i)
            if x != mask:
                zero.add(i)
        del val
    seen = {}
    for i in wires:
        assert dig[i] not in seen, ("two wires with equal values", m, D)
        seen[dig[i]] = i
    for i in gates:
        assert i in one and i in zero, ("constant gate", m, D)
        assert cdig[i] not in seen, ("gate equals the negation of a wire", m, D)
    return len(wires)


def test_query_decoder_scan(m, D):
    """Exhaustive single-gate replacement scan of the decoder part of the query circuit over every rank, observing
    the state v (= q_2 at z = 0; the coins pass changes on unchanged).  A replacement of decoder gate g changes the
    decoder outputs by columns Delta u_s (computed by re-evaluating g's cone inside the decoder); the chains are
    XOR-linear, so Delta v_p = XOR over s in R_p of Delta u_s.  Asserts that every replacement of every decoder gate
    changes some v_p on some rank.  Returns the number of (gate, replacement) pairs checked."""
    c, idx, z, q1, q2, v = build_query(m, D, 2)
    C = comb(m, D)
    mask = (1 << C) - 1
    val = _rank_cols(idx[1:], 0, C)
    for i, nd in enumerate(c.nodes):         # decoder part only (the chains are XOR gates, handled linearly)
        if nd[0] == "in":
            val.setdefault(i, 0)
        elif nd[0] == "g" and nd[1] != 0b0110:
            val[i] = _gate_eval(nd[1], val[nd[2]], val[nd[3]], mask)
    subs = subsets_colex(m, D)
    reach = c.reachable(v)
    single = {1 << s: s for s in range(C)}
    dec = set()
    for i in sorted(reach):
        nd = c.nodes[i]
        if nd[0] == "g" and nd[1] != 0b0110:
            dec.add(i)
    for i in sorted(reach):
        nd = c.nodes[i]
        if nd[0] == "g" and nd[1] == 0b0110:
            assert nd[2] not in dec or val[nd[2]] in single
            assert nd[3] not in dec or val[nd[3]] in single
    # decoder outputs: decoder wires (or literals) with a single-rank column that feed a chain gate
    uwire = {}
    for i in sorted(reach):
        nd = c.nodes[i]
        if nd[0] == "g" and nd[1] == 0b0110:
            for a in (nd[2], nd[3]):
                if a in dec or c.nodes[a][0] == "in":
                    if val[a] in single:
                        uwire[a] = single[val[a]]
    assert sorted(uwire.values()) == list(range(C)), "decoder outputs"
    consumers = {}
    for i in sorted(dec):
        nd = c.nodes[i]
        consumers.setdefault(nd[2], []).append(i)
        consumers.setdefault(nd[3], []).append(i)
    memb = [[p for p in subs[s]] for s in range(C)]
    checked = 0
    for g in sorted(dec):
        nd = c.nodes[g]
        desc, st = set(), [g]
        while st:
            u = st.pop()
            for x in consumers.get(u, ()):
                if x not in desc:
                    desc.add(x)
                    st.append(x)
        order = sorted(desc)
        reps = [0, mask, val[nd[2]], (~val[nd[2]]) & mask, val[nd[3]], (~val[nd[3]]) & mask]
        for rep in reps:
            v2 = {g: rep}
            get = lambda u: v2[u] if u in v2 else val[u]
            for u in order:
                ndu = c.nodes[u]
                v2[u] = _gate_eval(ndu[1], get(ndu[2]), get(ndu[3]), mask)
            dv = [0] * m
            for u, nv in v2.items():
                if u in uwire:
                    d = nv ^ val[u]
                    if d:
                        for p in memb[uwire[u]]:
                            dv[p] ^= d
            assert any(dv), ("removable query decoder gate", m, D, g)
            checked += 1
    return checked


def test_query():
    """Query circuit on the small cases (6, 3), (7, 3), (8, 3), (10, 5) with w = 2: count = G_Q; on every rank and
    coin vector (sampled for (10, 5)), q1 = z, q2 = z XOR 1_S and state 1_S; exhaustive single-gate replacement scan
    over all (index, coins) for m <= 8.  The listed points are checked by test_query_listed."""
    checked = 0
    for (m, D) in [(6, 3), (7, 3), (8, 3), (10, 5)]:
        c, idx, z, q1, q2, v = build_query(m, D, 2)
        assert c.count(q1 + q2 + v)[0] == GQ_formula(m, D)
        C = comb(m, D)
        subs = subsets_colex(m, D)
        asg = [tuple((i >> j) & 1 for j in range(len(idx))) + tuple((zv >> p) & 1 for p in range(m))
               for i in range(2 * C) for zv in range(1 << m)]
        if len(asg) > 40000:
            asg = asg[:: max(1, len(asg) // 40000)]
        cols, mask = _columns(idx + z, asg)
        outv = c.evaluate_sliced(cols, q1 + q2 + v, mask)
        for e, a in enumerate(asg):
            i = sum(bb << j for j, bb in enumerate(a[:len(idx)]))
            S = subs[i >> 1]
            for p in range(m):
                assert (outv[p] >> e) & 1 == a[len(idx) + p]
                assert (outv[m + p] >> e) & 1 == a[len(idx) + p] ^ (p in S)
                assert (outv[2 * m + p] >> e) & 1 == (p in S)
        if m <= 8:
            assert not scan_single_gate(c, cols, mask, q1 + q2), ("removable query gate", m, D)
        checked += len(asg)
    return checked


def test_query_listed():
    """At every listed point: G_Q by building and counting the query circuit, wire distinctness
    (test_query_wires) and the decoder replacement scan (test_query_decoder_scan)."""
    checked = 0
    for (m, D) in LISTED:
        c, idx, z, q1, q2, v = build_query(m, D)
        assert c.count(q1 + q2 + v)[0] == GQ_formula(m, D), ("GQ", m, D)
        del c, idx, z, q1, q2, v
        checked += test_query_wires(m, D) + test_query_decoder_scan(m, D)
    return checked


def test_preprocess():
    """Preprocessing of one position: count = Z(m, D) (procedure vs closed form) for every admissible (m, D) with
    m <= 16; for m <= 11 the exact XOR-linear form (set of D-subsets) of every stored bit equals f(y), and every
    gate's form has >= 2 terms and differs from every other wire's form (so no gate equals a constant, an input or
    another wire, or the negation of one: forms are homogeneous linear)."""
    checked = 0
    for m in range(6, 17):
        for D in range(3, m // 2 + 1, 2):
            c, a, Fv = build_preprocess(m, D)
            outs = [x for x in Fv if x is not None]
            assert c.count(outs)[0] == Z(m, D), ("Z", m, D)
            if m <= 11:
                subs = subsets_colex(m, D)
                form = {}
                for s, lit in enumerate(a):
                    form[lit[0]] = 1 << s
                for i, nd in enumerate(c.nodes):
                    if nd[0] == "g":
                        assert nd[1] == 0b0110
                        form[i] = form[nd[2]] ^ form[nd[3]]
                for y in range(1 << m):
                    exp = sum(1 << s for s, T in enumerate(subs) if all((y >> p) & 1 for p in T))
                    got = 0 if Fv[y] is None else form[Fv[y][0]]
                    assert got == exp, ("stored form", m, D, y)
                vals = list(form.values())
                assert len(set(vals)) == len(vals), ("two wires with equal forms", m, D)
                assert all(bin(form[i]).count("1") >= 2 for i, nd in enumerate(c.nodes) if nd[0] == "g")
                checked += len(vals)
            checked += 1
    return checked


def test_answer():
    """Answer circuit with read nodes (small w): NOT count m, read count V(m, r), every address q XOR 1_E in range
    and pairwise distinct, outputs = the blocks f(q XOR 1_E), on random databases and every q (m <= 8) or random q."""
    rnd = random.Random(5)
    checked = 0
    for (m, D, w) in [(6, 3, 4), (7, 3, 2), (8, 3, 4), (10, 5, 2)]:
        r = check_params(m, D)
        c, q, ans = build_answer(m, D, w)
        assert c.count(ans) == (m, V(m, r)), ("answer counts", m, D)
        x = rnd.getrandbits(w * comb(m, D))
        blocks = stored_blocks(m, D, w, x)
        qs = range(1 << m) if m <= 8 else rnd.sample(range(1 << m), 64)
        for qv in qs:
            out, addrs = c.evaluate({q[p][0]: (qv >> p) & 1 for p in range(m)}, ans, blocks)
            adr = sorted(addrs.values())
            assert adr == sorted(qv ^ sum(1 << p for p in E) for E in E_list(m, r)), ("addresses", m, D)
            assert len(set(adr)) == len(adr)
            exp = []
            for E in E_list(m, r):
                blk = blocks[qv ^ sum(1 << p for p in E)]
                exp += [(blk >> cc) & 1 for cc in range(w)]
            assert out == exp, ("answer function", m, D)
            checked += len(out)
    return checked


def _executions(m, D, w, rnd, count):
    """Real protocol executions (x, i, z): targeted single-monomial databases (proof.md section 4.5) for every
    index set S, read set E and copy, plus random ones.  Returns tuples (x, i, z)."""
    r = check_params(m, D)
    subs = subsets_colex(m, D)
    C = len(subs)
    rank = {T: s for s, T in enumerate(subs)}
    ex = []
    for s, S in enumerate(subs[: min(C, 6)]):
        for cc in range(w):
            i = w * s + cc
            oneS = sum(1 << p for p in S)
            for E in E_list(m, r):
                oneE = sum(1 << p for p in E)
                xS = 1 << (w * s + cc)
                ex += [(xS, i, oneS ^ oneE), (xS, i, oneE), (0, i, oneE)]
                Tdis = [T for T in subs if not set(T) & set(S)]
                if Tdis:
                    T = Tdis[0]
                    ex.append((1 << (w * rank[T] + cc), i, sum(1 << p for p in T)))
    while len(ex) < count:
        ex.append((rnd.getrandbits(w * C), rnd.randrange(w * C), rnd.getrandbits(m)))
    return ex


def _recon_inputs(m, D, w, x, i, blocks):
    """Inputs of the reconstruction on execution (x, i, z): answers of both servers, v, c."""
    r = check_params(m, D)
    subs = subsets_colex(m, D)
    b = w.bit_length() - 1
    S = subs[i >> b]
    return S, [blk for blk in blocks]


def test_reconstruct():
    """Reconstruction (small w): count = G_R; on real executions (targeted single-monomial databases for every
    index set, read set and copy, plus random executions) the output is x_i, and the single-gate replacement scan
    over these executions finds no removable gate (a scan over valid executions that finds every gate necessary is
    conclusive)."""
    rnd = random.Random(6)
    checked = 0
    for (m, D, w) in [(6, 3, 2), (7, 3, 4), (8, 3, 2), (10, 5, 2)]:
        r = check_params(m, D)
        Es = E_list(m, r)
        subs = subsets_colex(m, D)
        b = w.bit_length() - 1
        c, A1, A2, v, cb, out = build_reconstruct(m, D, w)
        assert c.count([out])[0] == GR_formula(m, D, w), ("GR", m, D, w)
        exs = _executions(m, D, w, rnd, 3000)
        asg, want = [], []
        cache = {}
        for (x, i, z) in exs:
            if x not in cache:
                cache[x] = stored_blocks(m, D, w, x)
            blocks = cache[x]
            S = subs[i >> b]
            q1, q2 = z, z ^ sum(1 << p for p in S)
            row = []
            for q in (q1, q2):
                for E in Es:
                    blk = blocks[q ^ sum(1 << p for p in E)]
                    row += [(blk >> cc) & 1 for cc in range(w)]
            row += [1 if p in S else 0 for p in range(m)] + [(i >> j) & 1 for j in range(b)]
            asg.append(tuple(row))
            want.append((x >> i) & 1)
        lits = [l for blk in A1 for l in blk] + [l for blk in A2 for l in blk] + v + cb
        cols, mask = _columns(lits, asg)
        o = c.evaluate_sliced(cols, [out], mask)[0]
        assert o == sum(bit << e for e, bit in enumerate(want)), ("reconstruct function", m, D, w)
        assert not scan_single_gate(c, cols, mask, [out]), ("removable reconstruction gate", m, D, w)
        checked += len(asg)
    return checked


def test_protocol():
    """Whole protocol with the four circuits (query with coins, answers with read nodes, reconstruction) on random
    databases, every index and random coins (small w)."""
    rnd = random.Random(7)
    checked = 0
    for (m, D, w) in [(7, 3, 2), (8, 3, 4), (10, 5, 2)]:
        r = check_params(m, D)
        n0 = w * comb(m, D)
        cq, idx, z, q1, q2, vv = build_query(m, D, w)
        ca, q, ans = build_answer(m, D, w)
        cr, A1, A2, v, cb, out = build_reconstruct(m, D, w)
        b = w.bit_length() - 1
        x = rnd.getrandbits(n0)
        blocks = stored_blocks(m, D, w, x)
        for i in range(n0):
            zv = rnd.getrandbits(m)
            inq = {idx[j][0]: (i >> j) & 1 for j in range(len(idx))}
            inq.update({z[p][0]: (zv >> p) & 1 for p in range(m)})
            qo, _ = cq.evaluate(inq, q1 + q2 + vv)
            a = []
            for jj in range(2):
                qq = qo[jj * m:(jj + 1) * m]
                ao, _ = ca.evaluate({q[p][0]: qq[p] for p in range(m)}, ans, blocks)
                a.append(ao)
            inr = {}
            for k in range(len(A1)):
                for cc in range(w):
                    inr[A1[k][cc][0]] = a[0][k * w + cc]
                    inr[A2[k][cc][0]] = a[1][k * w + cc]
            for p in range(m):
                inr[v[p][0]] = qo[2 * m + p]
            for j in range(b):
                inr[cb[j][0]] = (i >> j) & 1
            o, _ = cr.evaluate(inr, [out])
            assert o[0] == (x >> i) & 1, ("protocol", m, D, i)
            checked += 1
    return checked


def test_listed():
    """At every listed point: n0 = w C(m, D), S_j = w 2^m, R_j = B_j = V(m, r) recomputed as |E_list|, U_j = w R_j,
    G_A = m, C_q = m, C_a = w V; G_P = w Z(m, D) with Z recomputed by brute force over (p, y) for m <= 14; G_R
    recomputed term by term; G_Q = F(C - 1) + D C(m, D) built and counted (test_query)."""
    checked = 0
    for (m, D) in LISTED:
        r = check_params(m, D)
        p = point(m, D)
        s = p["servers"][0]
        assert p["n0"] == W * comb(m, D) and s["S"] == W << m
        assert s["R"] == s["B"] == len(E_list(m, r)) and s["U"] == W * s["R"] and s["GA"] == m == s["Cq"]
        assert s["Ca"] == W * s["R"] and s["GP"] == W * Z(m, D)
        if m <= 14:
            bf = 0
            for pp in range(m):
                for y in range(1 << m):
                    if (y >> pp) & 1:
                        t = bin(y >> pp).count("1")
                        a = bin(y & ((1 << pp) - 1)).count("1")
                        bf += (t <= D and a >= D - t + 1)
            assert bf == Z(m, D)
        pis = sum(1 for E in E_list(m, r) if len(E) >= 2)
        assert p["GR"] == pis + W * len(E_list(m, r)) + 2 * W * (len(E_list(m, r)) - 1) + RSEL(W)
        checked += 1
    return checked


def client_test():
    return test_rdec() + test_rsel() + test_query() + test_reconstruct()


def query_listed_test():
    return test_query_listed()


def server_test():
    return test_preprocess() + test_answer() + test_protocol() + test_listed()


def small_case_test():
    """All small-case tests of proof.md section 4.6 (rules section 9 interface)."""
    return client_test() + query_listed_test() + server_test()


# ============================================================================ checker records and entrypoint

def _cdp1(p):
    s = p["servers"][0]
    keys = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    return {"id": point_id(**p["params"]), "n0": str(p["n0"]),
            "s1": [str(s[f]) for f in keys], "s2": [str(s[f]) for f in keys],
            "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p"}


def _yukon_entrypoint():
    import json
    import sys
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 9}
    mode = req.get("mode")
    k = int(req.get("k", 9))
    listing = {"k": k, "pts": [_cdp1(p) for p in native_points()],
               "nominations": [{kk: str(v) for kk, v in o.items()} for o in nominations_detail(k)]}
    if mode == "client_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": client_test()}))
    elif mode == "query_listed_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": query_listed_test()}))
    elif mode == "server_test":
        out = {"mode": mode, "passed": True, "checked": server_test()}
        out.update(listing)
        print(json.dumps(out))
    elif mode == "small_case_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": small_case_test()}))
    elif mode == "size":
        out = {"mode": mode, "count": len(listing["pts"])}
        out.update(listing)
        print(json.dumps(out))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
