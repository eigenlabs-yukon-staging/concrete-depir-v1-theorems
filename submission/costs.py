#!/usr/bin/env python3
"""Cost script: two-server cube PIR (CGKS d = 3) whose server contractions use chained XOR tables ("cube tables"),
rules.md rev 6.4.  Standard library only, exact integers, deterministic.

  point(al, be, d3, runsA, runsB) -> the cost theorem of proof.md section 0 (n0 = d1 d2 d3, d1 = 2^al,
                          d2 = 2^be; runsA / runsB = odd compositions of d2 / d1 as run-length lists)
  native_points()      -> the declared native points
  client_test()        -> decoder, query and range selector: counts, functions, replacement scans
  reconstruct_test()   -> reconstruction (counts, function and scans over real executions), full client circuits
                          at the scored instance, term-by-term server counts at every listed point
  small_case_test()    -> client_test + reconstruct_test
  server_test()        -> preprocessing per position (exact XOR-linear form of every stored bit, counts, distinct
                          forms) at small and listed shapes; answer circuit with read nodes at small shapes against
                          the definition on random databases, protocol identity; chain function (exhaustive at one
                          position) and replacement scans; marginal-circuit scan

stdin JSON entrypoint (Yukon initial runs):
  {"mode": "client_test", "k": 9}
  {"mode": "reconstruct_test", "k": 9}    (also prints the listed points at 10^k, as mode size does)
  {"mode": "server_test", "k": 9}
  {"mode": "size", "k": K}
"""
import random
from array import array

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
    """Client-side cube shape for an index range [0, n0): d1 = 2^al, d2 = 2^be, d3 = ceil(n0 / (d1 d2)).  The client
    circuits depend only on (d1, d2, d3); for this scheme n0 = d1 d2 d3 exactly.  Returns (d1, d2, d3, D)."""
    if al < 1 or be < 1:
        raise ValueError("needs al, be >= 1")
    if n0 <= 1 << (al + be):
        raise ValueError("needs n0 > 2^(al + be)")
    d1, d2 = 1 << al, 1 << be
    d3 = -(-n0 // (1 << (al + be)))
    return d1, d2, d3, d1 + d2 + d3


def GQ_formula(n0, al, be):
    d1, d2, d3, D_ = dims(n0, al, be)
    return F(d1 - 1) + F(d2 - 1) + F(d3 - 1) + d1 + d2 + d3


def GR_formula(n0, al, be):
    d1, d2, d3, D_ = dims(n0, al, be)
    return d1 + d2 + d3 + RSEL(d1) + RSEL(d2) + RSEL(d3) + 2



# ============================================================================ cube tables: closed forms
def odd_composition(d, g):
    """Composition of d into an ODD number G of parts: G = floor(d/g) or floor(d/g) - 1 (whichever is odd), the
    first d - g G parts of size g + 1 and the rest of size g.  Needs g >= 1 and d - g G <= G."""
    if g < 1 or d < 2:
        raise ValueError("needs g >= 1, d >= 2")
    G0 = d // g
    G = G0 if G0 % 2 == 1 else G0 - 1
    if G < 1:
        raise ValueError("no odd composition")
    extra = d - g * G
    if extra > G:
        raise ValueError("no odd composition with parts g, g + 1")
    return [g + 1] * extra + [g] * (G - extra)


def runs_of(sizes):
    """Run-length list [(size, count), ...] of an explicit list of part sizes."""
    runs = []
    for gk in sizes:
        if runs and runs[-1][0] == gk:
            runs[-1] = (gk, runs[-1][1] + 1)
        else:
            runs.append((gk, 1))
    return tuple(runs)


def expand(runs):
    return [sz for sz, ct in runs for _ in range(ct)]


def check_odd_runs(d, runs):
    """A composition of d slices for one copy, as a run-length list of int pairs: every size >= 1, every count >= 1,
    sizes summing to d, an ODD number K >= 3 of parts, and every size >= 2 when K = 3 (proof.md section 0)."""
    if not _is_int(d):
        raise ValueError("d must be a Python int")
    runs = tuple(tuple(x) for x in runs)
    if not runs or any(len(x) != 2 or not (_is_int(x[0]) and _is_int(x[1])) for x in runs):
        raise ValueError("a composition is a non-empty list of (size, count) int pairs")
    if any(sz < 1 or ct < 1 for sz, ct in runs):
        raise ValueError("parts and counts must be >= 1")
    if sum(sz * ct for sz, ct in runs) != d:
        raise ValueError("composition does not sum to d")
    K = sum(ct for sz, ct in runs)
    if K % 2 == 0 or K < 3:
        raise ValueError("needs an odd number K >= 3 of parts")
    if K == 3 and any(sz < 2 for sz, ct in runs):
        raise ValueError("with K = 3 every part must be >= 2")
    return runs


def uniform_runs(d, g):
    """The listed composition odd_composition(d, g) as a run-length list (validated)."""
    return check_odd_runs(d, runs_of(odd_composition(d, g)))


def comp_counts(sizes):
    """(K, T, m): K parts, T = 1 + sum (2^{g_k} - 1) table blocks per batch, m = number of slices in odd-index
    groups (the shift Y_sh = XOR of those slices)."""
    G = len(sizes)
    T = 1 + sum((1 << gk) - 1 for gk in sizes)
    m = sum(gk for k, gk in enumerate(sizes) if k % 2 == 1)
    return G, T, m


def _is_int(v):
    return type(v) is int


def ct_dims(al, be, d3):
    if not (_is_int(al) and _is_int(be) and _is_int(d3)):
        raise ValueError("al, be, d3 must be Python ints")
    if al < 1 or be < 1 or d3 < 2:
        raise ValueError("needs al, be >= 1, d3 >= 2")
    d1, d2 = 1 << al, 1 << be
    if al < 1 or be < 1 or d3 < 2:
        raise ValueError("needs al, be >= 1, d3 >= 2")
    if (d1 * d3) % W or (d2 * d3) % W:
        raise ValueError("needs w | d1 d3 and w | d2 d3")
    n0 = d1 * d2 * d3
    return d1, d2, d3, n0, d1 * d3 // W, d2 * d3 // W


def ct_costs(al, be, d3, runsA, runsB):
    """Per-server quantities (proof.md section 0) for ANY admissible parameters: al, be >= 1, d3 >= 2, w | d1 d3,
    w | d2 d3, runsA an odd composition of d2 (copy A: chains over b, NA = d1 d3 / w batches) and runsB an odd
    composition of d1 (copy B: chains over a, NB = d2 d3 / w batches), each admissible per check_odd_runs."""
    d1, d2, d3, n0, NA, NB = ct_dims(al, be, d3)
    KA, TA, mA = comp_counts(expand(check_odd_runs(d2, runsA)))
    KB, TB, mB = comp_counts(expand(check_odd_runs(d1, runsB)))
    R = NA * KA + NB * KB
    gates = W * (NA * (KA - 1) + NB * (KB - 1)) + d1 * (2 * d3 - 1) + d3 * (2 * d1 - 1) + d2 * (2 * d3 - 1)
    GP = NA * W * ((TA - 1) + (mA - 1)) + NB * W * ((TB - 1) + (mB - 1))
    D = d1 + d2 + d3
    server = dict(S=W * (NA * TA + NB * TB), R=R, B=R, U=W * R, GA=gates, GP=GP, Cq=D, Ca=D)
    return n0, server


def point(al, be, d3, runsA, runsB, label=""):
    n0, server = ct_costs(al, be, d3, runsA, runsB)
    return dict(family="cube-tables", variant="ct-a%d-b%d-%s" % (al, be, label),
                params=dict(al=al, be=be, d3=d3, runsA=tuple(runsA), runsB=tuple(runsB), label=label), n0=n0,
                servers=[dict(server), dict(server)], GQ=GQ_formula(n0, al, be), GR=GR_formula(n0, al, be),
                kc="perfect", kp="perfect")


def scores(p):
    s = p["servers"]
    return dict(W=max(W * x["R"] + x["GA"] for x in s), S=max(x["S"] for x in s),
                C=max(x["Cq"] + x["Ca"] for x in s), L=p["GQ"] + p["GR"],
                P=max(x["S"] + x["GP"] for x in s))


def shape_for(k):
    """Listed shape at n = 10^k: al = be = round(k log2(10) / 3) capped at 15; d3 = the least multiple of
    step = 2^(15 - al) (step = 1 at al = 15) with d1 d2 d3 >= 10^k, and at least 2 step."""
    n = 10 ** k
    al = max(1, min(15, round(k * 3.321928094887362 / 3)))
    be = al
    step = 1 << (15 - min(al, be)) if min(al, be) < 15 else 1
    d3 = -(-n // ((1 << al) * (1 << be)))
    d3 = -(-d3 // step) * step
    d3 = max(d3, 2 * step)
    return al, be, d3


def params_for(k, g):
    """Uniform listed parameters: both copies use odd_composition(d, g)."""
    al, be, d3 = shape_for(k)
    return al, be, d3, uniform_runs(1 << be, g), uniform_runs(1 << al, g), "g%d" % g


def _copy_frontier(d, gmax=10):
    """Pareto frontier of (T, K) over the two-size odd compositions of d (parts g and g + 1, g = 1..gmax, the g + 1
    parts first, admissible per check_odd_runs), each with its run-length list; sorted by T ascending, K strictly
    descending."""
    opts = []
    for g in range(1, gmax + 1):
        for a in range(0, d // (g + 1) + 1):
            rem = d - (g + 1) * a
            if rem % g:
                continue
            b = rem // g
            K = a + b
            if K % 2 == 0 or K < 3 or (K == 3 and g == 1 and b > 0):
                continue
            runs = tuple(x for x in ((g + 1, a), (g, b)) if x[1] > 0)
            T = 1 + a * ((1 << (g + 1)) - 1) + b * ((1 << g) - 1)
            opts.append((T, K, runs))
    opts.sort()
    front = []
    for T, K, runs in opts:
        if not front or K < front[-1][1]:
            front.append((T, K, runs))
    return front


def sigma_params(k, sigma):
    """W-optimal listed parameters within storage S <= sigma 10^k at the listed shape: the pair of two-size odd
    compositions (one per copy) minimising NA KA + NB KB (hence W) subject to w (NA TA + NB TB) <= sigma 10^k.
    Two-pointer search over the per-copy (T, K) frontiers."""
    al, be, d3 = shape_for(k)
    d1, d2, d3_, n0, NA, NB = ct_dims(al, be, d3)
    gmax = CAP_GMAX if sigma == "cap" else 10
    FA, FB = _copy_frontier(d2, gmax), _copy_frontier(d1, gmax)
    budget = sigma_budget(k, sigma)
    best = None
    j = len(FB) - 1
    for TA, KA, rA in FA:
        while j >= 0 and W * (NA * TA + NB * FB[j][0]) > budget:
            j -= 1
        if j < 0:
            break
        TB, KB, rB = FB[j]
        key = (NA * KA + NB * KB, NA * TA + NB * TB)
        if best is None or key < best[0]:
            best = (key, rA, rB)
    if best is None:
        raise ValueError("no feasible composition")
    return al, be, d3, best[1], best[2], ("s%d" % sigma if sigma != "cap" else "cap")


GRID_K = list(range(9, 25))
LIST_G = (1, 2, 3, 4)
LIST_SIGMA = (4, 16, 64, "cap")    # "cap": the storage cap max(1000 n, 10^14) of rules 4.3
CAP_GMAX = 24


def sigma_budget(k, sigma):
    """Storage budget at n = 10^k: sigma n, or the storage cap max(1000 n, 10^14) for sigma = "cap"."""
    return max(1000 * 10 ** k, 10 ** 14) if sigma == "cap" else sigma * 10 ** k


def listed_params(k):
    """The listed parameter tuples at 10^k: uniform g = 1, 2, 3, 4, then the sigma_params pairs for sigma = 4, 16, 64
    (where feasible)."""
    out = [params_for(k, g) for g in LIST_G]
    for sg in LIST_SIGMA:
        try:
            out.append(sigma_params(k, sg))
        except ValueError:
            pass
    return out


def native_points():
    return [point(*prm) for k in GRID_K for prm in listed_params(k)]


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
    d1, d2, d3, D_ = dims(n0, al, be)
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
    d1, d2, d3, D_ = dims(n0, al, be)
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
    d1, d2, d3, D_ = dims(n0, al, be)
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
        d1, d2, d3, D_ = dims(n0, al, be)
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
    points (those <= 5 * 10^5); function on every valid input for M <= 1100; exhaustive replacement scan over all valid inputs (all
    M + 1 outputs observed) for M <= 130.  Covers every branch of rdec, including R = 0 with H = Ht."""
    checked = 0
    sizes = set(range(1, 3000))
    for p in native_points():
        d1, d2, d3, D_ = dims(p["n0"], p["params"]["al"], p["params"]["be"])
        for d in (d1, d2, d3):
            for M in (d - 1, (1 << kappa(d)) - 1):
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
    """Range selector: count for every d <= 1100 (and the listed sizes); function on every index and every unit
    vector for d <= 300 (the selector is XOR-linear in y for fixed index); exhaustive replacement scan over every
    y in {0,1}^d and every valid index for d <= 12."""
    checked = 0
    for d in list(range(2, 1101)) + [960, 1024]:
        cc = Circuit()
        k = (d - 1).bit_length()
        bits = [cc.input() for _ in range(k)]
        y = [cc.input() for _ in range(d)]
        out = build_rsel(cc, y, bits)
        g, _ = cc.count([out])
        assert g == RSEL(d), ("RSEL", d, g)
        if d <= 300 or d in (960, 1024):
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


def test_reconstruct():
    """Reconstruction circuit: count; exhaustive function and replacement scan over every answer pair and every
    valid index for the smallest shapes."""
    checked = 0
    for (n0, al, be) in SMALL:
        d1, d2, d3, D_ = dims(n0, al, be)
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
    d1, d2, d3, D_ = dims(n0, al, be)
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
        d1, d2, d3, D_ = dims(n0, al, be)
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



# ============================================================================ cube tables: circuits (proof.md 4.3-4.4)
def ct_layout(al, be, d3, runsA, runsB, label=""):
    """Storage layout.  Copy A (contraction over b): batch gamma in [0, NA) covers plane-A cells pi = gamma w + p,
    (a, c) = (pi mod d1, pi div d1); its tables occupy blocks gamma TA .. gamma TA + TA - 1.  Copy B (contraction over
    a): batch gamma in [0, NB) covers plane-B cells pi = gamma w + p, (b, c) = (pi mod d2, pi div d2), blocks
    NA TA + gamma TB ..  In a batch, table k (group k = slices s_k .. s_k + g_k - 1) occupies blocks b_k .. b_k +
    2^{g_k} - 1 (b_0 = 0, b_{k+1} = b_k + 2^{g_k} - 1), entry o = Ysh + P_k + L_k(o)."""
    d1, d2, d3, n0, NA, NB = ct_dims(al, be, d3)
    out = {}
    for name, d, runs, Nb in (("A", d2, runsA, NA), ("B", d1, runsB, NB)):
        sizes = expand(check_odd_runs(d, runs))
        st, u = [], 0
        for gk in sizes:
            st.append(u)
            u += gk
        bases, b = [], 0
        for gk in sizes:
            bases.append(b)
            b += (1 << gk) - 1
        out[name] = dict(sizes=sizes, starts=st, bases=bases, T=b + 1, N=Nb)
    out["A"]["base"] = 0
    out["B"]["base"] = NA * out["A"]["T"]
    out.update(d1=d1, d2=d2, d3=d3, n0=n0, NA=NA, NB=NB, nblocks=NA * out["A"]["T"] + NB * out["B"]["T"])
    return out


def cell_index(lay, copy, gamma, p, u):
    """Database index of slice u at position p of batch gamma of a copy (A: slice = b; B: slice = a)."""
    d1, d2 = lay["d1"], lay["d2"]
    pi = gamma * W + p
    if copy == "A":
        a, c = pi % d1, pi // d1
        return a + d1 * u + d1 * d2 * c
    b, c = pi % d2, pi // d2
    return u + d1 * b + d1 * d2 * c


def build_preprocess_batch(lay, copy, gamma, positions=None):
    """Preprocessing circuit of one batch of one copy, restricted to the given positions (default: all w).  The
    batch circuit is the disjoint union of identical per-position circuits (no wire is shared between positions).
    Per position: Ysh = XOR of the slices of the odd-index groups (left to right: m - 1 XORs); T_0[0] = Ysh; for
    each table k and o = 1 .. 2^{g_k} - 1, T_k[o] = T_k[o - 2^j] XOR slice(s_k + j), j = top bit of o (1 XOR);
    T_k[0] = T_{k-1}[last] (shared block).  Inputs: one wire per (position, slice).  Outputs: per position, the
    T stored bits of the batch in block order."""
    L = lay[copy]
    sizes, st = L["sizes"], L["starts"]
    c = Circuit()
    positions = list(range(W)) if positions is None else positions
    xin, outs = {}, {}
    for p in positions:
        sl = [c.input() for _ in range(sum(sizes))]
        for u in range(len(sl)):
            xin[(p, u)] = sl[u]
        odd = [u for k, gk in enumerate(sizes) if k % 2 == 1 for u in range(st[k], st[k] + gk)]
        ysh = sl[odd[0]]
        for u in odd[1:]:
            ysh = c.XOR(ysh, sl[u])
        blocks_out = [ysh]
        prev = ysh
        for k, gk in enumerate(sizes):
            ent = {0: prev}
            for o in range(1, 1 << gk):
                j = o.bit_length() - 1
                ent[o] = c.XOR(ent[o - (1 << j)], sl[st[k] + j])
                blocks_out.append(ent[o])
            prev = ent[(1 << gk) - 1]
        outs[p] = blocks_out
    return c, xin, outs


def build_answer(al, be, d3, runsA, runsB, label=""):
    """Answer circuit of one server.  Input (s1, s2, s3).  Copy A, batch gamma: read k at constant base
    base_A + gamma TA + b_k with offset the s2 bits of group k; per position, a left-to-right XOR chain of the GA
    read wires gives Y[a, c] (= XOR_b s2_b x_abc).  Copy B likewise with s1 gives U[b, c] (= XOR_a s1_a x_abc).
    Then P1[a] = XOR_c (s3_c AND Y[a, c]), P3[c] = XOR_a (s1_a AND Y[a, c]), P2[b] = XOR_c (s3_c AND U[b, c])
    (left-to-right chains).  Outputs (P1, P2, P3)."""
    lay = ct_layout(al, be, d3, runsA, runsB)
    d1, d2, d3 = lay["d1"], lay["d2"], lay["d3"]
    c = Circuit()
    q = [c.input() for _ in range(d1 + d2 + d3)]
    s1, s2, s3 = q[:d1], q[d1:d1 + d2], q[d1 + d2:]
    Y, U = {}, {}
    for copy, sq, res in (("A", s2, Y), ("B", s1, U)):
        L = lay[copy]
        for gamma in range(L["N"]):
            reads = []
            for k, gk in enumerate(L["sizes"]):
                _, o = c.read(L["base"] + gamma * L["T"] + L["bases"][k], [sq[L["starts"][k] + j] for j in range(gk)])
                reads.append(o)
            for p in range(W):
                acc = reads[0][p]
                for k in range(1, len(reads)):
                    acc = c.XOR(acc, reads[k][p])
                pi = gamma * W + p
                if copy == "A":
                    res[(pi % d1, pi // d1)] = acc
                else:
                    res[(pi % d2, pi // d2)] = acc
    return c, q, build_marginals(c, s1, s3, Y, U, d1, d2, d3), lay


def build_marginals(c, s1, s3, Y, U, d1, d2, d3):
    """P1[a] = XOR_c (s3_c AND Y[a, c]), P2[b] = XOR_c (s3_c AND U[b, c]), P3[c] = XOR_a (s1_a AND Y[a, c]),
    left-to-right chains: d1 (2 d3 - 1) + d2 (2 d3 - 1) + d3 (2 d1 - 1) gates."""
    P1, P2, P3 = [], [], []
    for a in range(d1):
        acc = c.AND(s3[0], Y[(a, 0)])
        for cc in range(1, d3):
            acc = c.XOR(acc, c.AND(s3[cc], Y[(a, cc)]))
        P1.append(acc)
    for b in range(d2):
        acc = c.AND(s3[0], U[(b, 0)])
        for cc in range(1, d3):
            acc = c.XOR(acc, c.AND(s3[cc], U[(b, cc)]))
        P2.append(acc)
    for cc in range(d3):
        acc = c.AND(s1[0], Y[(0, cc)])
        for a in range(1, d1):
            acc = c.XOR(acc, c.AND(s1[a], Y[(a, cc)]))
        P3.append(acc)
    return P1 + P2 + P3


# ============================================================================ server tests
def _expected_sets(lay, copy):
    """Per batch block -> slice set (bitmask over slices) of proof.md section 1: Ysh + P_k + L_k(o)."""
    L = lay[copy]
    sizes, st = L["sizes"], L["starts"]
    ysh = 0
    for k, gk in enumerate(sizes):
        if k % 2 == 1:
            ysh |= ((1 << gk) - 1) << st[k]
    exp = [ysh]
    P = 0
    for k, gk in enumerate(sizes):
        for o in range(1, 1 << gk):
            Lo = sum(1 << (st[k] + j) for j in range(gk) if (o >> j) & 1)
            exp.append(ysh ^ P ^ Lo)
        P ^= ((1 << gk) - 1) << st[k]
    return exp


def _lin_forms(c, inputs_forms, nodes):
    """XOR-linear forms (bitmask) of the given gate nodes; asserts every gate is XOR/XNOR of two linear wires."""
    val = dict(inputs_forms)
    for i in nodes:
        nd = c.nodes[i]
        if nd[0] == "g":
            assert nd[1] in (6, 9), "non-XOR preprocessing gate"
            val[i] = val[nd[2]] ^ val[nd[3]]
    return val


# small shapes (al, be, d3, runsA, runsB): uniform and non-uniform odd compositions (K in {3, 5, 7, 13, 15}; parts 1..6,
# size-1 parts only with K >= 5; a large part first, last or in the middle; the two copies different)
CT_SMALL = [(3, 3, 4096, ((3, 2), (2, 1)), ((3, 2), (2, 1))),
            (3, 4, 4096, ((3, 2), (2, 5)), ((3, 2), (2, 1))),
            (3, 3, 4096, ((2, 1), (4, 1), (2, 1)), ((2, 2), (4, 1))),
            (4, 4, 2048, ((4, 1), (3, 4)), ((4, 1), (3, 4))),
            (4, 4, 2048, ((6, 1), (2, 3), (4, 1)), ((5, 1), (2, 1), (3, 1), (2, 1), (4, 1))),
            (3, 3, 4096, ((1, 2), (2, 3)), ((1, 6), (2, 1))),
            (3, 3, 4096, ((2, 1), (1, 6)), ((1, 1), (2, 1), (1, 1), (3, 1), (1, 1))),
            (4, 4, 2048, ((2, 1), (1, 14)), ((1, 3), (4, 1), (1, 9)))]
CT_LISTED = [prm[:5] for prm in [params_for(9, g) for g in (1, 2, 3, 4)] + [sigma_params(9, sg) for sg in (4, 16, 64)]]


def test_preprocess():
    """For small and listed shapes, both copies, batches 0 and last, positions 0, 1 and w - 1: per-position gate
    count = (T - 1) + (m - 1) (so the batch has w times that and G_P follows); every stored bit's form is exactly
    Ysh + P_k + L_k(o) of its block; every gate is an XOR whose output form differs from both input forms, has at
    least 2 slices, and differs from every other wire's form (inputs and gates) -- no gate is replaceable by a
    constant, an input, a negation or another wire."""
    checked = 0
    for prm in CT_SMALL + CT_LISTED:
        lay = ct_layout(*prm)
        for copy in ("A", "B"):
            L = lay[copy]
            G, T, m = comp_counts(L["sizes"])
            exp = _expected_sets(lay, copy)
            assert len(exp) == T
            for gamma in sorted({0, L["N"] - 1}):
                pos = [0, 1, W - 1]
                c, xin, outs = build_preprocess_batch(lay, copy, gamma, pos)
                live = [o for p in pos for o in outs[p]]
                g, _ = c.count(live)
                assert g == len(pos) * ((T - 1) + (m - 1)), ("GP per position", prm, copy, g)
                for p in pos:
                    forms = {xin[(p, u)][0]: 1 << u for u in range(sum(L["sizes"]))}
                    nodes = sorted(c.reachable(outs[p]))
                    val = _lin_forms(c, forms, nodes)
                    for blk, (o, ng) in enumerate(outs[p]):
                        assert ng == 0 and val[o] == exp[blk], ("stored form", prm, copy, blk)
                    seen = {}
                    for i in nodes:
                        f = val[i]
                        assert f not in seen, ("two wires with the same form", prm, copy, p)
                        seen[f] = i
                        nd = c.nodes[i]
                        if nd[0] == "g":
                            assert bin(f).count("1") >= 2 and f != val[nd[2]] and f != val[nd[3]]
                    checked += len(nodes)
        assert ct_costs(*prm)[1]["GP"] == sum(
            lay[cp]["N"] * W * (comp_counts(lay[cp]["sizes"])[1] - 1 + comp_counts(lay[cp]["sizes"])[2] - 1)
            for cp in ("A", "B"))
    return checked


def _stored_blocks(lay, x):
    """The stored blocks (ints, bit p = position p) for database x (list of bits), from the layout definition."""
    blocks = []
    for copy in ("A", "B"):
        L = lay[copy]
        exp = _expected_sets(lay, copy)
        nsl = sum(L["sizes"])
        for gamma in range(L["N"]):
            sl = []
            for u in range(nsl):
                v = 0
                for p in range(W):
                    if x[cell_index(lay, copy, gamma, p, u)]:
                        v |= 1 << p
                sl.append(v)
            for e in exp:
                v = 0
                for u in range(nsl):
                    if (e >> u) & 1:
                        v ^= sl[u]
                blocks.append(v)
    return blocks


def test_answer():
    """Answer circuit with read nodes at the small shapes: gate count = G_A and read count = R (closed forms);
    on random databases and queries (including s = 0 and all-ones), the outputs equal (P1, P2, P3) of the
    definition, the read addresses are in range, at most R distinct blocks are read, exactly R for s = 0; and the protocol
    identity y1[i1] + y2[i2] + y3[i3] = x_i holds on random executions."""
    rng = random.Random(5)
    checked = 0
    for prm in CT_SMALL[:3] + CT_SMALL[5:6]:
        n0, server = ct_costs(*prm)
        al, be = prm[0], prm[1]
        c, q, outs, lay = build_answer(*prm)
        g, rd = c.count(outs)
        assert g == server["GA"] and rd == server["R"], ("GA/R", prm, g, rd)
        d1, d2, d3 = lay["d1"], lay["d2"], lay["d3"]
        D = d1 + d2 + d3
        for trial in range(3):
            x = [rng.getrandbits(1) for _ in range(n0)]
            store = _stored_blocks(lay, x)
            assert len(store) * W == server["S"]
            for qv in ([0] * D, [1] * D, [rng.getrandbits(1) for _ in range(D)]):
                got, addrs = c.evaluate({q[u][0]: qv[u] for u in range(D)}, outs, store)
                want = _answers_formula(n0, al, be, x, qv[:d1], qv[d1:d1 + d2], qv[d1 + d2:])
                assert got == want, ("answer", prm, trial)
                nb = len(set(addrs.values()))
                assert nb <= server["R"] and (nb == server["R"] or any(qv)), ("distinct blocks", prm)
                assert all(0 <= v < len(store) for v in addrs.values())
                checked += D
            i = rng.randrange(n0)
            ia, ib, ic = i % d1, (i >> al) % d2, i >> (al + be)
            z = [rng.getrandbits(1) for _ in range(D)]
            z2 = list(z)
            for u in (ia, d1 + ib, d1 + d2 + ic):
                z2[u] ^= 1
            A1, _ = c.evaluate({q[u][0]: z[u] for u in range(D)}, outs, store)
            A2, _ = c.evaluate({q[u][0]: z2[u] for u in range(D)}, outs, store)
            assert A1[ia] ^ A2[ia] ^ A1[d1 + ib] ^ A2[d1 + ib] ^ A1[d1 + d2 + ic] ^ A2[d1 + d2 + ic] == x[i]
        del c
    return checked


def test_chain_scan():
    """Replacement scan of the chain gates of one position (both copies, small shapes) on real executions: every
    value of the group offsets (all 2^d query vectors of the contracted coordinate) and every database supported on
    the d cells of that position.  Each chain gate is replaced by 0, 1 and every non-descendant wire of the cone
    (read wires of that position, query wires, other chain gates) and its negation; the chain output (Y or U) must
    change on some execution.  (Y feeds s3_c AND Y into the XOR chain of P1[a] and U feeds P2[b]; with s3_c = 1 a
    change of the chain output flips that answer bit.)"""
    checked = 0
    for prm in CT_SMALL:
        lay = ct_layout(*prm)
        for copy in ("A", "B"):
            L = lay[copy]
            sizes, st, bases = L["sizes"], L["starts"], L["bases"]
            d = sum(sizes)
            exp = _expected_sets(lay, copy)
            G = len(sizes)
            if d <= 8:
                execs = [(qv, xv) for qv in range(1 << d) for xv in range(1 << d)]
            else:
                rng = random.Random(3)
                execs = [(rng.getrandbits(d), rng.getrandbits(d)) for _ in range(20000)]
            E = len(execs)
            mask = (1 << E) - 1
            # read wire k at this position: bit of the entry selected by the group's offset
            rd = []
            for k, gk in enumerate(sizes):
                col = 0
                for e, (qv, xv) in enumerate(execs):
                    o = (qv >> st[k]) & ((1 << gk) - 1)
                    if bin(exp[bases[k] + o] & xv).count("1") & 1:
                        col |= 1 << e
                rd.append(col)
            qcols = [sum(((qv >> u) & 1) << e for e, (qv, xv) in enumerate(execs)) for u in range(d)]
            chain = [rd[0]]
            for k in range(1, G):
                chain.append(chain[-1] ^ rd[k])
            outcol = chain[-1]
            want = sum((bin(qv & xv).count("1") & 1) << e for e, (qv, xv) in enumerate(execs))
            assert outcol == want, ("chain output", prm, copy)
            for k in range(1, G):                       # gate k: chain[k-1] XOR rd[k]
                cands = [0, mask] + rd + qcols + chain[:k]
                for cv in cands + [~v & mask for v in cands]:
                    new = cv
                    for kk in range(k + 1, G):
                        new ^= rd[kk]
                    assert new != outcol, ("removable chain gate", prm, copy, k)
                    checked += 1
    return checked


def test_marginal_scan():
    """The marginal circuit (build_marginals) at the small shapes, bit-sliced over 1024 random REAL executions
    (random database and query; Y and U computed from them by the definition): outputs equal the definition, and
    every gate's column differs from 0, 1, both inputs and their negations, and from every other wire's column and
    its negation.  Every gate reaches an output through XOR gates only, or (an AND) directly into an XOR chain,
    so a gate whose column changes changes an output: a sampled scan that finds every gate necessary is
    conclusive, as all its executions are valid."""
    rng = random.Random(9)
    checked = 0
    for prm in CT_SMALL[:2]:
        al, be, d3 = prm[0], prm[1], prm[2]
        d1, d2 = 1 << al, 1 << be
        n0 = d1 * d2 * d3
        E = 1024
        mask = (1 << E) - 1
        c = Circuit()
        s1 = [c.input() for _ in range(d1)]
        s3 = [c.input() for _ in range(d3)]
        Yl = {(a, cc): c.input() for a in range(d1) for cc in range(d3)}
        Ul = {(b, cc): c.input() for b in range(d2) for cc in range(d3)}
        outs = build_marginals(c, s1, s3, Yl, Ul, d1, d2, d3)
        assert c.count(outs)[0] == d1 * (2 * d3 - 1) + d2 * (2 * d3 - 1) + d3 * (2 * d1 - 1)
        cols = {}
        S1 = [rng.getrandbits(E) for _ in range(d1)]
        S2 = [rng.getrandbits(E) for _ in range(d2)]
        S3 = [rng.getrandbits(E) for _ in range(d3)]
        X = {}
        for lit, col in zip(s1, S1):
            cols[lit[0]] = col
        for lit, col in zip(s3, S3):
            cols[lit[0]] = col
        Ycol = {(a, cc): 0 for a in range(d1) for cc in range(d3)}
        Ucol = {(b, cc): 0 for b in range(d2) for cc in range(d3)}
        for cc in range(d3):
            for b in range(d2):
                for a in range(d1):
                    xc = rng.getrandbits(E)
                    Ycol[(a, cc)] ^= xc & S2[b]
                    Ucol[(b, cc)] ^= xc & S1[a]
        for key, lit in Yl.items():
            cols[lit[0]] = Ycol[key]
        for key, lit in Ul.items():
            cols[lit[0]] = Ucol[key]
        # evaluate all wires
        val = {}
        for i, nd in enumerate(c.nodes):
            if nd[0] == "in":
                val[i] = cols.get(i, 0)
            elif nd[0] == "g":
                tt, a_, b_ = nd[1], val[nd[2]], val[nd[3]]
                o = 0
                if tt & 1:
                    o |= ~a_ & ~b_
                if tt & 2:
                    o |= ~a_ & b_
                if tt & 4:
                    o |= a_ & ~b_
                if tt & 8:
                    o |= a_ & b_
                val[i] = o & mask
        # outputs against the definition
        for a in range(d1):
            want = 0
            for cc in range(d3):
                want ^= S3[cc] & Ycol[(a, cc)]
            assert val[outs[a][0]] ^ (mask if outs[a][1] else 0) == want
        for b in range(d2):
            want = 0
            for cc in range(d3):
                want ^= S3[cc] & Ucol[(b, cc)]
            o = outs[d1 + b]
            assert val[o[0]] ^ (mask if o[1] else 0) == want
        for cc in range(d3):
            want = 0
            for a in range(d1):
                want ^= S1[a] & Ycol[(a, cc)]
            o = outs[d1 + d2 + cc]
            assert val[o[0]] ^ (mask if o[1] else 0) == want
        # collisions: a gate equal to a constant, an input, another wire, or a negation thereof
        index = {}
        for i, v in val.items():
            index.setdefault(v, []).append(i)
        for i, nd in enumerate(c.nodes):
            if nd[0] != "g":
                continue
            v = val[i]
            assert v != 0 and v != mask, ("constant gate", prm, i)
            assert len(index[v]) == 1 and (~v & mask) not in index, ("gate equals another wire", prm, i)
            checked += 1
        del c, val, index
    return checked


def test_listed_counts():
    """At the scored instance (al = be = 10, d3 = 960): the full query and reconstruction circuits are built and
    counted against G_Q and G_R (the range selectors of sizes 960 and 1024 are checked in test_rsel).  At every
    listed point, G_A, R, S and G_P are recomputed term by term (per batch, per chain, per
    marginal chain, per table) and compared with ct_costs."""
    al, be, d3 = shape_for(9)
    n0 = (1 << al) * (1 << be) * d3
    c, idx, z, q1, q2 = build_query(n0, al, be)
    assert c.count(q1 + q2)[0] == GQ_formula(n0, al, be) == 6302
    rc, A1, A2, ridx, rout = build_reconstruct(n0, al, be)
    assert rc.count([rout])[0] == GR_formula(n0, al, be) == 9349
    del c, rc
    for p in native_points():
        pr = p["params"]
        d1, d2, d3_, n0_, NA, NB = ct_dims(pr["al"], pr["be"], pr["d3"])
        GA = R = S = GP = 0
        for d, runs, Nb in ((d2, pr["runsA"], NA), (d1, pr["runsB"], NB)):
            sizes = expand(runs)
            assert sum(sizes) == d and len(sizes) % 2 == 1 and len(sizes) >= 3 and min(sizes) >= 1
            assert len(sizes) >= 5 or min(sizes) >= 2
            blocks_per_batch = 1 + sum((1 << gk) - 1 for gk in sizes)
            odd_slices = sum(sizes[1::2])
            R += Nb * len(sizes)
            GA += Nb * W * (len(sizes) - 1)
            S += Nb * W * blocks_per_batch
            GP += Nb * W * ((blocks_per_batch - 1) + (odd_slices - 1))
        GA += d1 * (d3_ + (d3_ - 1)) + d2 * (d3_ + (d3_ - 1)) + d3_ * (d1 + (d1 - 1))
        sv = p["servers"][0]
        assert (GA, R, S, GP) == (sv["GA"], sv["R"], sv["S"], sv["GP"]), ("listed", pr)
        assert sv["B"] == R and sv["U"] == W * R and sv["Cq"] == sv["Ca"] == d1 + d2 + d3_
    # sigma-optimal listing: storage budget respected at every k, and at k = 9 the two-pointer optimum equals an
    # exhaustive search over all pairs of two-size odd compositions
    for k in GRID_K:
        for sg in LIST_SIGMA:
            al_, be_, d3s, rA, rB, lab = sigma_params(k, sg)
            assert ct_costs(al_, be_, d3s, rA, rB)[1]["S"] <= sigma_budget(k, sg)
    al_, be_, d3s = shape_for(9)
    d1, d2, _, _, NA, NB = ct_dims(al_, be_, d3s)
    FA = _copy_frontier(d2)
    for sg in LIST_SIGMA:
        allA = []
        for g in range(1, (CAP_GMAX if sg == "cap" else 10) + 1):
            for a in range(0, d2 // (g + 1) + 1):
                rem = d2 - (g + 1) * a
                if rem % g == 0 and (a + rem // g) % 2 == 1 and a + rem // g >= 3 and not (
                        a + rem // g == 3 and g == 1 and rem > 0):
                    allA.append((1 + a * ((1 << (g + 1)) - 1) + (rem // g) * ((1 << g) - 1), a + rem // g))
        best = min(NA * KA + NB * KB for TA, KA in allA for TB, KB in allA
                   if W * (NA * TA + NB * TB) <= sigma_budget(9, sg))
        _, _, _, rA, rB, _ = sigma_params(9, sg)
        assert NA * len(expand(rA)) + NB * len(expand(rB)) == best, ("sigma optimum", sg)
    return 1


def server_test():
    total = 0
    total += test_preprocess()
    total += test_answer()
    total += test_chain_scan()
    total += test_marginal_scan()
    return total


def client_test():
    return test_rdec() + test_query() + test_rsel()


def reconstruct_test():
    total = test_reconstruct() + test_reconstruct_real() + test_listed_counts()
    for p in native_points():
        prm = p["params"]
        n0, server = ct_costs(prm["al"], prm["be"], prm["d3"], prm["runsA"], prm["runsB"])
        assert scores(p)["W"] == W * server["R"] + server["GA"] and server["U"] <= server["S"]
    return total


def small_case_test(verbose=False):
    return client_test() + reconstruct_test()


# ============================================================================ Yukon entrypoint
def _cdp1(p, k=9):
    s1, s2 = p["servers"]
    keys = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    pr = p["params"]
    return {
        "id": "ct_a%d_b%d_%s_1e%d" % (pr["al"], pr["be"], pr["label"], k),
        "n0": str(p["n0"]),
        "s1": [str(s1[f]) for f in keys],
        "s2": [str(s2[f]) for f in keys],
        "gq": str(p["GQ"]), "gr": str(p["GR"]),
        "kc": "p", "kp": "p",
    }


def _yukon_entrypoint():
    import json
    import sys
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 9}
    mode = req.get("mode")
    if mode == "client_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": client_test()}))
    elif mode == "reconstruct_test":
        checked = reconstruct_test()
        k = int(req.get("k", 9))
        pts = [point(*prm) for prm in listed_params(k)]
        print(json.dumps({"mode": mode, "passed": True, "checked": checked, "k": k,
                          "pts": [_cdp1(p, k) for p in pts],
                          "headline_scores": {kk: str(v) for kk, v in scores(pts[[q[5] for q in listed_params(k)].index(HEADLINE_LABEL)]).items()}}))
    elif mode == "small_case_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": small_case_test()}))
    elif mode == "server_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": server_test()}))
    elif mode == "size":
        k = int(req["k"])
        pts = [point(*prm) for prm in listed_params(k)]
        print(json.dumps({"mode": "size", "k": k, "count": len(pts), "pts": [_cdp1(p, k) for p in pts],
                          "headline_scores": {kk: str(v) for kk, v in scores(pts[[q[5] for q in listed_params(k)].index(HEADLINE_LABEL)]).items()}}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


HEADLINE_LABEL = "cap"     # the scored headline at k = 9 (label of listed_params)


if __name__ == "__main__":
    _yukon_entrypoint()
