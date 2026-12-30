#!/usr/bin/env python3
"""Cost script: two-server PIR from 3-uniform triple layouts (a k-partite generalisation of the CGKS cube,
rules.md rev 6.4).  Standard library only, exact integers, deterministic."""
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



# ============================================================================ layouts (proof.md section 1)
def colex_triples(k, T):
    """The first T triples {a < b < c} of [0, k) in colex order (by c, then b, then a), written (c, b, a)."""
    out = []
    for cc in range(2, k):
        for b in range(1, cc):
            for a in range(b):
                if len(out) == T:
                    return out
                out.append((cc, b, a))
    return out


def comb3(k):
    return k * (k - 1) * (k - 2) // 6


def check_layout(betas, blocks):
    """The theorem's range (uniform layouts): k >= 3 groups of the same size 2^beta (beta >= 1) and the first T
    colex triples as blocks, with C(k - 1, 3) < T <= C(k, 3) (so every group occurs in a block), and beta >= 2 or
    T >= 4 (so that no group of 2-coordinate size lies in every block)."""
    k = len(betas)
    if k < 3 or any((type(b) is not int) or b < 1 or b != betas[0] for b in betas):
        raise ValueError("needs k >= 3 groups of one size 2^beta, beta >= 1")
    T = len(blocks)
    if not comb3(k - 1) < T <= comb3(k):
        raise ValueError("needs C(k - 1, 3) < T <= C(k, 3)")
    if betas[0] == 1 and T < 4:
        raise ValueError("needs beta >= 2 or T >= 4")
    if [tuple(b) for b in blocks] != colex_triples(k, T):
        raise ValueError("the blocks are the first T colex triples")
    return True


def layout(k, beta, T):
    return [beta] * k, colex_triples(k, T)


class Geometry:
    """Derived quantities of a layout (proof.md section 1)."""

    def __init__(self, betas, blocks):
        check_layout(betas, blocks)
        self.betas = list(betas)
        self.blocks = [tuple(b) for b in blocks]
        self.k = len(betas)
        self.T = len(blocks)
        self.sizes = [1 << b for b in betas]
        self.goff = [sum(self.sizes[:g]) for g in range(self.k)]     # first coordinate of group g
        self.m = sum(self.sizes)
        self.nus = [sum(betas[g] for g in b) for b in self.blocks]
        self.starts = []
        s = 0
        for nu in self.nus:
            self.starts.append(s)
            s += 1 << nu
        self.n0 = s
        self.numin = self.nus[-1]
        self.Nc = self.n0 >> self.numin                               # cells of size 2^numin
        self.ell = (self.n0 - 1).bit_length()
        # shift of each role: role 1 (first group of the triple) holds the high offset bits
        self.shift = []
        for b in self.blocks:
            s3 = 0
            s2 = betas[b[2]]
            s1 = betas[b[1]] + betas[b[2]]
            self.shift.append((s1, s2, s3))
        self.cells = [range(self.starts[t] >> self.numin, (self.starts[t] + (1 << self.nus[t])) >> self.numin)
                      for t in range(self.T)]
        self.full = (1 << self.Nc) - 1
        self.A = [0] * self.k                       # cell set (bitmask) of the blocks containing g
        self.Csh = [dict() for _ in range(self.k)]  # shift -> cell set
        self.cnt = [0] * self.k                     # number of blocks containing g
        for t, b in enumerate(self.blocks):
            cm = 0
            for c in self.cells[t]:
                cm |= 1 << c
            for r, g in enumerate(b):
                self.A[g] |= cm
                sh = self.shift[t][r]
                self.Csh[g][sh] = self.Csh[g].get(sh, 0) | cm
                self.cnt[g] += 1
        self.pairs = sorted(set(frozenset((b[0], b[1])) for b in self.blocks), key=sorted)

    def locate(self, i):
        """Index i -> (t, (o1, o2, o3)) with o_r the offset of the role-r group."""
        assert 0 <= i < self.n0
        if not hasattr(self, "_cell_block"):
            self._cell_block = [t for t in range(self.T) for _ in self.cells[t]]
        t = self._cell_block[i >> self.numin]
        off = i - self.starts[t]
        b = self.blocks[t]
        sh = self.shift[t]
        return t, tuple((off >> sh[r]) & (self.sizes[b[r]] - 1) for r in range(3))

    def index_of(self, t, offs):
        sh = self.shift[t]
        return self.starts[t] + sum(o << sh[r] for r, o in enumerate(offs))

    def support(self, i):
        """The three coordinates of index i (E(i) of proof.md section 1)."""
        t, offs = self.locate(i)
        return tuple(self.goff[g] + o for g, o in zip(self.blocks[t], offs))


# ============================================================================ client circuits (proof.md section 4)
def build_decode(c, idx, G):
    """The index decoder of proof.md section 4.2.  idx: the ell index literals (LSB first).
    Returns per group g: (b_g, o_g) with b_g = [g in the block of i] (True when every block contains g) and o_g
    the beta_g literals of the offset of g in that block (all 0 when b_g = 0 and g has two or more roles)."""
    numin, Nc = G.numin, G.Nc
    top = idx[numin:]
    assert len(top) == ((Nc - 1).bit_length() if Nc > 1 else 0)
    known = {}
    known_list = []

    def add_known(sset, lit):
        """Record a wire by its cell set (and its negation by the complement set)."""
        if sset not in known:
            known[sset] = lit
            known_list.append((sset, lit))
        cs = G.full ^ sset
        if cs not in known:
            known[cs] = NEG(lit)

    cells = None
    if Nc > 1:
        cells = rdec(c, top, Nc - 1)
        # cell sets of every top literal and every decoder wire (all are functions of the cell index)
        cols = {}
        for j, lit in enumerate(top):
            cols[lit[0]] = sum(1 << v for v in range(Nc) if (v >> j) & 1)
        val = {}
        for nid, nd in enumerate(c.nodes):
            if nd[0] == "in":
                val[nid] = cols.get(nid, 0)
            elif nd[0] == "g":
                val[nid] = _gate_eval(nd[1], val[nd[2]], val[nd[3]], G.full)
        for nid, v in val.items():
            if nd_is_top_or_gate(c, nid, cols):
                add_known(v, (nid, False))
        for lit in top:                      # both polarities of a top index wire are decoder outputs
            v = cols[lit[0]] ^ G.full
            if v not in [s_ for s_, _ in known_list]:
                known_list.append((v, NEG((lit[0], False))))
    full = G.full

    def orset(S):
        """OR of the cells in S (bitmask): an existing wire with exactly this cell set if there is one; otherwise S
        is covered greedily by pairwise disjoint existing wires (each time the largest existing wire whose set lies
        in the uncovered part, ties by smallest least cell, then by creation order), and these pieces are ORed
        left to right, every partial union that already exists as a wire being reused."""
        if S == full:
            return True
        if S in known:
            return known[S]
        R = S
        pieces = []
        while R:
            best = None
            for s_, lit in known_list:
                if s_ and s_ & ~R == 0:
                    key = (-bin(s_).count("1"), (s_ & -s_).bit_length())
                    if best is None or key < best[0]:
                        best = (key, s_, lit)
            pieces.append((best[1], best[2]))
            R &= ~best[1]
        acc_s, acc = pieces[0]
        for s_, lit in pieces[1:]:
            acc_s |= s_
            if acc_s in known:
                acc = known[acc_s]
            else:
                acc = c.gate(0b1110, acc, lit)
                add_known(acc_s, acc)
        return acc

    out = []
    for g in range(G.k):
        bg = orset(G.A[g])
        sh = G.Csh[g]
        if len(sh) == 1:
            s0 = next(iter(sh))
            o = idx[s0:s0 + G.betas[g]]
        else:
            cs = [(orset(S), s0) for s0, S in sorted(sh.items())]
            o = []
            for p in range(G.betas[g]):
                acc = None
                for cw, s0 in cs:
                    t = c.AND(cw, idx[s0 + p])
                    acc = t if acc is None else c.gate(0b1110, acc, t)
                o.append(acc)
        out.append((bg, o))
    return out


def nd_is_top_or_gate(c, nid, cols):
    nd = c.nodes[nid]
    return nd[0] == "g" or nid in cols


def den(c, bits, e, inside=False):
    """Enabled decoder EDEC (proof.md section 4.3): outputs e AND [v = u] for u in [0, 2^b), v on the b literals
    `bits` (LSB first); with e = True it is RDEC(2^b - 1).  inside=True: every bit is 0 whenever e = 0 (the
    multiplexed offsets), so e AND v_top = v_top needs no gate."""
    b = len(bits)
    if e is True:
        return rdec(c, bits, (1 << b) - 1)
    if b == 1:
        return [c.AND(e, NEG(bits[0])), bits[0] if inside else c.AND(e, bits[0])]
    kL = (b + 1) // 2
    lo = rdec(c, bits[:kL], (1 << kL) - 1)
    hi = den(c, bits[kL:], e, inside)
    return [c.AND(hi[u >> kL], lo[u & ((1 << kL) - 1)]) for u in range(1 << b)]


def build_query(G):
    """Inputs: ell index wires and m coins.  Outputs q1 = z, q2 = z XOR E(i), and the client state E(i)."""
    c = Circuit()
    idx = [c.input() for _ in range(G.ell)]
    z = [c.input() for _ in range(G.m)]
    dec = build_decode(c, idx, G)
    E = []
    for g, (bg, o) in enumerate(dec):
        E += den(c, o, bg, inside=len(G.Csh[g]) > 1)
    q2 = [c.XOR(z[j], E[j]) for j in range(G.m)]
    return c, idx, z, list(z), q2, E


def build_reconstruct(G):
    """Inputs: the two answers (m bits each) and the client state E(i) (m bits, the indicator of supp(i), output
    by the query circuit).  Output x_i = XOR_u E_u AND (A1_u XOR A2_u) (balanced XOR tree): 3m - 1 gates."""
    c = Circuit()
    A1 = [c.input() for _ in range(G.m)]
    A2 = [c.input() for _ in range(G.m)]
    Es = [c.input() for _ in range(G.m)]
    level = [c.AND(Es[u], c.XOR(A1[u], A2[u])) for u in range(G.m)]
    while len(level) > 1:       # balanced XOR tree: pair neighbours, an odd last element moves up unchanged
        nxt = [c.XOR(level[q], level[q + 1]) for q in range(0, len(level) - 1, 2)]
        if len(level) % 2:
            nxt.append(level[-1])
        level = nxt
    return c, A1, A2, Es, level[0]


_CLIENT_MEMO = {}


def client_counts(G):
    key = (tuple(G.betas), tuple(G.blocks))
    if key not in _CLIENT_MEMO:
        cq = build_query(G)
        gq = cq[0].count(cq[3] + cq[4] + cq[5])[0]
        cr = build_reconstruct(G)
        gr = cr[0].count([cr[4]])[0]
        _CLIENT_MEMO[key] = (gq, gr)
    return _CLIENT_MEMO[key]


# ============================================================================ server (proof.md section 4.4)
def GA_formula(G):
    """G_A = sum_t (4 N_t + 3 V_t - D_t) + sum over distinct pairs {g_t1, g_t2} of s_g1 s_g2
             + sum_g (c_g - 1) s_g."""
    s = G.sizes
    tot = 0
    for b in G.blocks:
        N = s[b[0]] * s[b[1]] * s[b[2]]
        V = s[b[0]] * s[b[1]]
        D = s[b[0]] + s[b[1]] + s[b[2]]
        tot += 4 * N + 3 * V - D
    for p in G.pairs:
        a, b = sorted(p)
        tot += s[a] * s[b]
    tot += sum((G.cnt[g] - 1) * s[g] for g in range(G.k))
    return tot


def build_answer(G, with_reads=True):
    """One server's answer circuit for query (z_g)_g.  Reads every block at its constant address (with_reads=False
    replaces the read outputs by free inputs, for the scans only; the gates are identical).  Output: the m answer
    bits A_(g,o) = XOR over the blocks t containing g of the marginal of block t at g."""
    c = Circuit()
    q = [c.input() for _ in range(G.m)]
    zg = [q[G.goff[g]:G.goff[g] + G.sizes[g]] for g in range(G.k)]
    if with_reads:
        N = -(-G.n0 // W)
        blk = [c.read(r, [])[1] for r in range(N)]
        xw = lambda pos: blk[pos // W][pos % W]
        xin = None
    else:
        xin = [c.input() for _ in range(G.n0)]
        xw = lambda pos: xin[pos]
    marg = [[] for _ in range(G.k)]
    for t, (g1, g2, g3) in enumerate(G.blocks):
        d1, d2, d3 = G.sizes[g3], G.sizes[g2], G.sizes[g1]       # cube axes a (low), b, c (high)
        s1, s2, s3 = zg[g3], zg[g2], zg[g1]
        base = G.starts[t]
        V = d2 * d3
        U = []
        for rho in range(V):
            acc = None
            for a in range(d1):
                tt = c.AND(s1[a], xw(base + a + d1 * rho))
                acc = tt if acc is None else c.XOR(acc, tt)
            U.append(acc)
        P2 = []
        for b in range(d2):
            acc = None
            for cc in range(d3):
                tt = c.AND(s3[cc], U[b + d2 * cc])
                acc = tt if acc is None else c.XOR(acc, tt)
            P2.append(acc)
        P3 = []
        for cc in range(d3):
            acc = None
            for b in range(d2):
                tt = c.AND(s2[b], U[b + d2 * cc])
                acc = tt if acc is None else c.XOR(acc, tt)
            P3.append(acc)
        msk = [c.AND(s2[rho % d2], s3[rho // d2]) for rho in range(V)]
        P1 = []
        for a in range(d1):
            acc = None
            for rho in range(V):
                tt = c.AND(msk[rho], xw(base + a + d1 * rho))
                acc = tt if acc is None else c.XOR(acc, tt)
            P1.append(acc)
        marg[g3].append(P1)
        marg[g2].append(P2)
        marg[g1].append(P3)
    out = []
    for g in range(G.k):
        for o in range(G.sizes[g]):
            acc = None
            for P in marg[g]:
                acc = P[o] if acc is None else c.XOR(acc, P[o])
            out.append(acc)
    return c, q, xin, out


def answers_sparse(G, ones, Z):
    """The set of coordinates j with A_j(z) = 1, for z the indicator of the coordinate set Z (proof.md section 1)."""
    A = set()
    for p in ones:
        u, v, w_ = G.support(p)
        if v in Z and w_ in Z:
            A ^= {u}
        if u in Z and w_ in Z:
            A ^= {v}
        if u in Z and v in Z:
            A ^= {w_}
    return A


# ============================================================================ certificates (proof.md section 4.6)
class BDD:
    """Reduced ordered BDD over the ell index bits (variable level v = index bit ell - 1 - v, MSB first).
    Node 0 = false, 1 = true.  Canonical: two functions are equal iff their node ids are equal."""

    def __init__(self, ell):
        self.ell = ell
        self.var = [ell, ell]
        self.lo = [0, 1]
        self.hi = [0, 1]
        self.uniq = {}
        self.memo = {}

    def mk(self, v, l, h):
        if l == h:
            return l
        key = (v, l, h)
        r = self.uniq.get(key)
        if r is None:
            r = len(self.var)
            self.var.append(v)
            self.lo.append(l)
            self.hi.append(h)
            self.uniq[key] = r
        return r

    def bit(self, j):
        return self.mk(self.ell - 1 - j, 0, 1)

    def apply(self, tt, f, g):
        """Truth table tt (bit 2x + y = op(x, y)) applied to f, g."""
        if f <= 1 and g <= 1:
            return (tt >> (2 * f + g)) & 1
        key = (tt, f, g)
        r = self.memo.get(key)
        if r is not None:
            return r
        vf, vg = self.var[f], self.var[g]
        v = min(vf, vg)
        f0, f1 = (self.lo[f], self.hi[f]) if vf == v else (f, f)
        g0, g1 = (self.lo[g], self.hi[g]) if vg == v else (g, g)
        r = self.mk(v, self.apply(tt, f0, g0), self.apply(tt, f1, g1))
        self.memo[key] = r
        return r

    def NOT(self, f):
        return self.apply(0b0011, f, 0)        # op(x, y) = not x

    def less_than(self, n0):
        """[i < n0] on ell bits."""
        if n0 >> self.ell:
            return 1
        r = 0
        # build from LSB up: lt_j = [i mod 2^(j+1) < n0 mod 2^(j+1)]
        for j in range(self.ell):
            b = self.bit(j)
            if (n0 >> j) & 1:
                # bit 1 in n0: i_j = 0 -> less; i_j = 1 -> rest decides
                r = self.apply(0b1011, b, r)   # op(b, r) = (not b) or r
            else:
                r = self.apply(0b0010, b, r)   # op(b, r) = (not b) and r
        return r


def index_only_nodes(c, idx_nodes):
    """Nodes (inputs and gates) whose value depends only on the index inputs."""
    io = set(idx_nodes)
    for nid, nd in enumerate(c.nodes):
        if nd[0] == "g" and nd[2] in io and nd[3] in io:
            io.add(nid)
    return io


def distinct_index_wires(c, idx, reach):
    """Certificate of proof.md section 4.6: among the reachable gates that depend only on the index, no gate is a
    constant, equal to another such wire or to an index literal, or to the negation of one, on the valid
    indices i < n0.  Returns the number of wires certified."""
    ell = len(idx)
    n0 = c._n0
    B = BDD(ell)
    valid = B.less_than(n0)
    idx_nodes = [l[0] for l in idx]
    io = index_only_nodes(c, idx_nodes)
    f = {}
    seen = {}
    for j, nid in enumerate(idx_nodes):
        f[nid] = B.bit(j)
        r = B.apply(0b1000, f[nid], valid)
        nr = B.apply(0b1000, B.NOT(f[nid]), valid)
        seen.setdefault(r, nid)
        seen.setdefault(nr, ("neg", nid))
    cnt = 0
    for nid in sorted(io):
        nd = c.nodes[nid]
        if nd[0] != "g":
            continue
        f[nid] = B.apply(nd[1], f[nd[2]], f[nd[3]])
        if nid not in reach:
            continue
        r = B.apply(0b1000, f[nid], valid)
        assert r != 0 and r != valid, ("constant index wire", nid)
        assert r not in seen, ("index wire equal to another wire", nid, seen[r])
        nr = B.apply(0b1000, B.NOT(f[nid]), valid)
        assert nr not in seen, ("index wire equal to the negation of another wire", nid, seen[nr])
        seen[r] = nid
        seen[nr] = ("neg", nid)
        cnt += 1
    return cnt


def fault_scan(c, cols, mask, outs, gates=None):
    """Single-gate replacement scan ({0, 1, a, ~a, b, ~b}) over the executions encoded in the columns, with
    event-driven propagation and early exit.  Returns the list of (gate, replacement) pairs under which every
    output is unchanged on every execution (empty = every gate is necessary on these executions)."""
    val = {}
    for i, nd in enumerate(c.nodes):
        if nd[0] == "in":
            val[i] = cols.get(i, 0)
        elif nd[0] == "g":
            val[i] = _gate_eval(nd[1], val[nd[2]], val[nd[3]], mask)
    reach = c.reachable(outs)
    consumers = {}
    for i in reach:
        nd = c.nodes[i]
        if nd[0] == "g":
            consumers.setdefault(nd[2], []).append(i)
            consumers.setdefault(nd[3], []).append(i)
    outset = {}
    for (o, ng) in outs:
        outset.setdefault(o, True)
    import heapq
    found = []
    todo = sorted(v for v in reach if c.nodes[v][0] == "g") if gates is None else gates
    for g in todo:
        nd = c.nodes[g]
        a, b = val[nd[2]], val[nd[3]]
        for ri, rep in enumerate((0, mask, a, (~a) & mask, b, (~b) & mask)):
            if rep == val[g]:
                found.append((g, ri))
                continue
            if g in outset:
                continue
            v2 = {g: rep}
            heap = list(consumers.get(g, ()))
            heapq.heapify(heap)
            inq = set(heap)
            hit = False
            while heap:
                u = heapq.heappop(heap)
                ndu = c.nodes[u]
                x = v2.get(ndu[2], val[ndu[2]])
                y = v2.get(ndu[3], val[ndu[3]])
                nv = _gate_eval(ndu[1], x, y, mask)
                if nv == val[u]:
                    continue
                if u in outset:
                    hit = True
                    break
                v2[u] = nv
                for w_ in consumers.get(u, ()):
                    if w_ not in inq:
                        inq.add(w_)
                        heapq.heappush(heap, w_)
            if not hit:
                found.append((g, ri))
    return found


# ============================================================================ exact functional tests (proof.md section 4.6)
ONE = frozenset()


def _anf(t):
    """Algebraic normal form of the 2-input table t (bit 2a + b = value at (a, b)): coefficients of 1, a, b, ab."""
    t0, t1, t2, t3 = t & 1, (t >> 1) & 1, (t >> 2) & 1, (t >> 3) & 1
    return t0, t0 ^ t2, t0 ^ t1, t0 ^ t1 ^ t2 ^ t3


def _pmul(A, B):
    r = set()
    for a in A:
        for b in B:
            r ^= {a | b}       # frozenset union (x^2 = x)
    return r


def poly_eval(c, inval, out_lits, rbit=None):
    """Exact GF(2) polynomial (set of monomials; a monomial is a frozenset of variables, ONE = frozenset() is the
    constant 1) of every output literal.  inval maps every input node feeding the outputs to a polynomial (a
    constant is set() or {ONE});
    rbit(read_node, p) gives the polynomial of bit p of a read node (constant addresses only)."""
    reach = c.reachable(out_lits)
    uses = {}
    for nid in reach:
        nd = c.nodes[nid]
        if nd[0] == "g":
            for a in (nd[2], nd[3]):
                uses[a] = uses.get(a, 0) + 1
    for (n, ng) in out_lits:
        uses[n] = uses.get(n, 0) + 1
    val = {}

    def take(a):
        """The value of node a for one consumer; the stored copy is dropped after its last use."""
        uses[a] -= 1
        if uses[a] == 0:
            return val.pop(a)
        return set(val[a])

    for nid in sorted(reach):
        nd = c.nodes[nid]
        if nd[0] == "in":
            val[nid] = set(inval[nid])
        elif nd[0] == "g":
            c0, ca, cb, cab = _anf(nd[1])
            if cab:
                A, B = val[nd[2]], val[nd[3]]
                prod = _pmul(A, B)
            A, B = take(nd[2]), take(nd[3])
            r = prod if cab else set()
            if c0:
                r ^= {ONE}
            if ca:
                r ^= A
            if cb:
                r ^= B
            val[nid] = r
        elif nd[0] == "read":
            assert nd[2] == (), "poly_eval: read address must be constant"
        else:
            val[nid] = set(rbit(nd[1], nd[2]))
    res = []
    for (n, ng) in out_lits:
        res.append(take(n) ^ ({ONE} if ng else set()))
    return res


def test_recon_exact(G, rc, A1, A2, Es, rout):
    """The reconstruction circuit's output is, as a polynomial over ALL its 3m inputs, exactly
    XOR_u E_u (A1_u + A2_u); its gate count is 3m - 1."""
    m = G.m
    inval = {}
    for u in range(m):
        inval[A1[u][0]] = {frozenset([u])}
        inval[A2[u][0]] = {frozenset([m + u])}
        inval[Es[u][0]] = {frozenset([2 * m + u])}
    want = set()
    for u in range(m):
        want ^= {frozenset([2 * m + u, u]), frozenset([2 * m + u, m + u])}
    assert poly_eval(rc, inval, [rout])[0] == want, ("reconstruction polynomial",)
    assert rc.count([rout])[0] == 3 * m - 1, ("G_R",)
    return 1


def test_query_exact(G, c, idx, z, q1, q2, E):
    """For EVERY valid index i: the query outputs, as polynomials in all m coins, are exactly q1_u = z_u,
    q2_u = z_u + [u in supp(i)] and E_u = [u in supp(i)]."""
    m = G.m
    outs = q1 + q2 + E
    for i in range(G.n0):
        inval = {idx[j][0]: ({ONE} if (i >> j) & 1 else set()) for j in range(G.ell)}
        for u in range(m):
            inval[z[u][0]] = {frozenset([u])}
        val = poly_eval(c, inval, outs)
        sup = set(G.support(i))
        for u in range(m):
            e = {ONE} if u in sup else set()
            zu = {frozenset([u])}
            assert val[u] == zu and val[m + u] == zu ^ e and val[2 * m + u] == e, ("query", i, u)
    return G.n0


def index_bdds(c, idx, B):
    """BDD (over the ell index bits) of every node that depends only on the index inputs."""
    idx_nodes = [l[0] for l in idx]
    io = index_only_nodes(c, idx_nodes)
    f = {}
    for j, nid in enumerate(idx_nodes):
        f[nid] = B.bit(j)
    for nid in sorted(io):
        nd = c.nodes[nid]
        if nd[0] == "g":
            f[nid] = B.apply(nd[1], f[nd[2]], f[nd[3]])
    return f


def test_query_bdd(G, c, idx, z, q1, q2, E):
    """Exact query function at a (large) layout, over all n0 valid indices and all coins: q1_u is the coin wire z_u;
    q2_u is a single gate on z_u and an index-only wire whose function, on the valid indices, is
    [u in supp(i)] (compared as canonical BDDs); E_u (the client state) is that same function."""
    B = BDD(G.ell)
    valid = B.less_than(G.n0)
    f = index_bdds(c, idx, B)
    beta = G.betas[0]
    s = 1 << beta
    sig = (2 * beta, beta, 0)

    def lit(l):
        r = f[l[0]]
        return B.NOT(r) if l[1] else r

    def eq_field(lo, nb, v):
        r = 1
        for j in range(lo, lo + nb):
            r = B.apply(0b1000, r, B.bit(j) if (v >> (j - lo)) & 1 else B.NOT(B.bit(j)))
        return r

    nbf = G.ell - 3 * beta
    cellbdd = [eq_field(3 * beta, nbf, t) for t in range(G.T)]
    for g in range(G.k):
        Rset = [0, 0, 0]
        for t, b in enumerate(G.blocks):
            for r in range(3):
                if b[r] == g:
                    Rset[r] = B.apply(0b1110, Rset[r], cellbdd[t])
        for o in range(s):
            u = G.goff[g] + o
            want = 0
            for r in range(3):
                if Rset[r]:
                    want = B.apply(0b1110, want, B.apply(0b1000, Rset[r], eq_field(sig[r], beta, o)))
            want = B.apply(0b1000, want, valid)
            assert q1[u] == z[u], ("q1", u)
            e = lit(E[u])
            assert B.apply(0b1000, e, valid) == want, ("E function", u)
            n, ng = q2[u]
            nd = c.nodes[n]
            assert nd[0] == "g" and z[u][0] in (nd[2], nd[3]), ("q2 structure", u)
            oth = nd[3] if nd[2] == z[u][0] else nd[2]
            assert oth in f, ("q2 other input is index-only", u)
            for zv in (0, 1):
                fa = zv if nd[2] == z[u][0] else f[nd[2]]
                fb = zv if nd[3] == z[u][0] else f[nd[3]]
                r = B.apply(nd[1], fa, fb)
                if ng:
                    r = B.NOT(r)
                r = B.apply(0b1000, r, valid)
                assert r == (want if zv == 0 else B.apply(0b1000, B.NOT(want), valid)), ("q2 function", u, zv)
    return G.m


def answer_polys_expected(G):
    """A_u = XOR over indices p with u in supp(p) of x_p times the product of q over supp(p) minus u, as polynomials
    (variables: q_u = u, x_p = m + p)."""
    m = G.m
    want = [set() for _ in range(m)]
    for p in range(G.n0):
        u, v, w_ = G.support(p)
        X = m + p
        want[u] ^= {frozenset((X, v, w_))}
        want[v] ^= {frozenset((X, u, w_))}
        want[w_] ^= {frozenset((X, u, v))}
    return want


def test_answer_exact(G, identity=True):
    """The answer circuit WITH its read nodes: every output is, as a polynomial over all m query bits and all n0
    stored bits, exactly A_u of proof.md section 1 (so the answer is right for every query and every database);
    the read addresses are the constants 0..N-1.  With identity=True also the protocol identity of section 2 as
    polynomials, for every index: XOR_{u in supp(i)} A_u(z) + A_u(z + 1_supp(i)) = x_i for all z and all x."""
    m = G.m
    N = -(-G.n0 // W)
    ac, aq, _, aout = build_answer(G, with_reads=True)
    inval = {aq[u][0]: {frozenset([u])} for u in range(m)}

    def rb(rid, p):
        pos = ac.nodes[rid][1] * W + p
        return {frozenset([m + pos])} if pos < G.n0 else set()

    reach = ac.reachable(aout)
    assert sorted(ac.nodes[v][1] for v in reach if ac.nodes[v][0] == "read") == list(range(N))
    P = poly_eval(ac, inval, aout, rbit=rb)
    # P[u] == A_u: every monomial of P[u] is a term x_p q_v q_w of A_u (u in supp(p), {v, w} = supp(p) - u), and
    # P[u] has as many (distinct) monomials as A_u has terms; equivalent to comparing with answer_polys_expected.
    nterms = [0] * m
    for p in range(G.n0):
        for u in G.support(p):
            nterms[u] += 1
    for u in range(m):
        assert len(P[u]) == nterms[u], ("answer polynomial size", u)
        for mono in P[u]:
            xs = [v for v in mono if v >= m]
            assert len(mono) == 3 and len(xs) == 1, ("answer monomial shape", u)
            p = xs[0] - m
            assert set(G.support(p)) == (mono - {xs[0]}) | {u} and u not in mono, ("answer monomial", u)
    if identity:
        from itertools import combinations
        for i in range(G.n0):
            sup = G.support(i)
            supset = frozenset(sup)
            acc = set()
            for u in sup:
                for mono in P[u]:
                    acc ^= {mono}
                    S = mono & supset
                    base = mono - S
                    for r in range(len(S) + 1):      # (q + 1)^S = sum over subsets T of S of q^T
                        for Tset in combinations(sorted(S), r):
                            acc ^= {base | frozenset(Tset)}
            assert acc == {frozenset([m + i])}, ("protocol identity", G.k, G.T, i)
    return m


def test_answer_distinct(G):
    """Kind-3 certificate for the answer circuit (its valid inputs are ALL queries and ALL databases): every gate's
    exact GF(2) polynomial over the query and stored bits is non-zero and has no constant term (so no gate is a
    constant or the negation of a wire), and the polynomials of all gates and inputs are pairwise distinct (so no gate
    equals another wire)."""
    m = G.m
    ac, aq, _, aout = build_answer(G, with_reads=True)
    reach = ac.reachable(aout)
    val = {}
    seen = {}
    for u in range(m):
        val[aq[u][0]] = frozenset([frozenset([u])])
        seen[val[aq[u][0]]] = aq[u][0]
    cnt = 0
    for nid in sorted(reach):
        nd = ac.nodes[nid]
        if nd[0] == "rbit":
            pos = ac.nodes[nd[1]][1] * W + nd[2]
            if pos < G.n0:
                val[nid] = frozenset([frozenset([m + pos])])
                assert val[nid] not in seen
                seen[val[nid]] = nid
            else:
                val[nid] = frozenset()
        elif nd[0] == "g":
            A, B = val[nd[2]], val[nd[3]]
            c0, ca, cb, cab = _anf(nd[1])
            r = _pmul(A, B) if cab else set()
            if c0:
                r ^= {ONE}
            if ca:
                r ^= A
            if cb:
                r ^= B
            r = frozenset(r)
            assert r and ONE not in r, ("constant or constant-term answer gate", nid)
            assert r not in seen, ("answer gate equal to another wire", nid, seen[r])
            seen[r] = nid
            val[nid] = r
            cnt += 1
    return cnt


# ============================================================================ execution families (proof.md 4.7)
def query_execs(G, rng, per_block=4):
    """Valid indices: for every coordinate (g, o) an index whose block contains g with offset o (block and other
    offsets random), and per_block random indices in every block."""
    blocks_of = [[t for t in range(G.T) if g in G.blocks[t]] for g in range(G.k)]
    out = []
    for g in range(G.k):
        for o in range(G.sizes[g]):
            t = rng.choice(blocks_of[g])
            offs = [o if G.blocks[t][r] == g else rng.randrange(G.sizes[G.blocks[t][r]]) for r in range(3)]
            out.append(G.index_of(t, offs))
    for t in range(G.T):
        b = G.blocks[t]
        full = [G.sizes[g] - 1 for g in b]
        out.append(G.index_of(t, [0, 0, 0]))                        # per-cell role patterns (section 4.6)
        for r in range(3):
            out.append(G.index_of(t, [full[q] if q == r else 0 for q in range(3)]))
        out.append(G.index_of(t, full))
        for _ in range(per_block):
            out.append(G.index_of(t, [rng.randrange(G.sizes[g]) for g in b]))
    return out


def query_cols(G, c, idx, z, execs, rng):
    E = len(execs)
    mask = (1 << E) - 1
    cols = {}
    for j, lit in enumerate(idx):
        cols[lit[0]] = sum(1 << e for e, i in enumerate(execs) if (i >> j) & 1)
    for lit in z:
        cols[lit[0]] = rng.getrandbits(E)
    return cols, mask


def recon_execs(G, rng, per_block=4):
    """Real protocol executions (x, i, z) given as (i, z1, ones) with `ones` the stored positions holding a 1
    (proof.md section 4.6, families F0 to F5); the answers are computed by answers_sparse."""
    blocks_of = [[t for t in range(G.T) if g in G.blocks[t]] for g in range(G.k)]
    out = []

    def line(t, offs, r):
        g = G.blocks[t][r]
        return [G.index_of(t, [o if q == r else offs[q] for q in range(3)]) for o in range(G.sizes[g])]

    def unit(j):
        return frozenset([j])

    def fam1(t, offs, r, swap, force=None):
        i = G.index_of(t, offs)
        sup = G.support(i)
        z1 = unit(sup[r])
        if swap:
            z1 = frozenset(j for j in sup if j != sup[r])
        ones = [p for p in line(t, offs, r) if (rng.getrandbits(1) or (force == 1 and p == i))
                and not (force == 0 and p == i)]
        return (i, z1, ones)

    for g in range(G.k):
        for o in range(G.sizes[g]):
            for swap, force in ((False, 1), (True, 1), (False, 0)):
                t = rng.choice(blocks_of[g])
                r = G.blocks[t].index(g)
                offs = [o if q == r else rng.randrange(G.sizes[G.blocks[t][q]]) for q in range(3)]
                out.append(fam1(t, offs, r, swap, force))
    for t in range(G.T):
        b = G.blocks[t]
        offsets = [[0, 0, 0], [G.sizes[g] - 1 for g in b]]
        offsets += [[rng.randrange(G.sizes[g]) for g in b] for _ in range(per_block)]
        for offs in offsets:
            i = G.index_of(t, offs)
            sup = G.support(i)
            r = rng.randrange(3)
            out.append(fam1(t, offs, r, rng.getrandbits(1)))                       # F1 / F1'
            g = b[r]
            o2 = rng.randrange(G.sizes[g] - 1)
            o2 = o2 if o2 < offs[r] else o2 + 1
            i2 = G.index_of(t, [o2 if q == r else offs[q] for q in range(3)])
            z1 = frozenset((sup[r], G.goff[g] + o2))
            out.append((i, z1, [p for p in (i, i2) if rng.getrandbits(1)] or [i2]))  # F2
            out.append((i, frozenset(), [i]))                                        # F3
            z1 = frozenset(j for j in range(G.m) if rng.getrandbits(1))
            ones = sorted(set([i] + [rng.randrange(G.n0) for _ in range(6)]))
            out.append((i, z1, ones))                                                # F4
    # F5: a random line through a group g' outside the block of i, so that a wrongly enabled g' shows
    pair_blocks = {}
    for t2, b2 in enumerate(G.blocks):
        for q in range(3):
            pair_blocks.setdefault(b2[q], []).append(t2)
    for t in range(G.T):
        b = G.blocks[t]
        for gp in range(G.k):
            if gp in b:
                continue
            cand = [t2 for t2 in pair_blocks[gp] if any(h in b for h in G.blocks[t2] if h != gp)]
            if not cand:
                continue
            t2 = rng.choice(cand)
            b2 = G.blocks[t2]
            rq = b2.index(gp)
            q2 = [q for q in range(3) if q != rq and b2[q] in b][0]
            q3 = [q for q in range(3) if q not in (rq, q2)][0]
            offs = [rng.randrange(G.sizes[g]) for g in b]
            i = G.index_of(t, offs)
            sup = G.support(i)
            u = sup[b.index(b2[q2])]                     # a coordinate of E(i), in group b2[q2]
            h = b2[q3]
            if h in b:                                   # pick an offset of h different from the one in i
                oi = sup[b.index(h)] - G.goff[h]
                ov = rng.randrange(G.sizes[h] - 1)
                ov = ov if ov < oi else ov + 1
            else:
                ov = rng.randrange(G.sizes[h])
            v = G.goff[h] + ov
            offs2 = [0, 0, 0]
            offs2[q2] = u - G.goff[b2[q2]]
            offs2[q3] = ov
            z1 = frozenset((u, v))
            for dense in ((True, False) if G.T <= 100 else (True,)):
                ones = []
                for o in range(G.sizes[gp]):
                    offs2[rq] = o
                    if dense or rng.getrandbits(1):
                        ones.append(G.index_of(t2, offs2))
                if rng.getrandbits(1):
                    ones.append(i)
                out.append((i, z1, sorted(set(ones))))
    out.append((0, frozenset(), []))                                                 # F0
    return out


def _col(es, E):
    b = bytearray((E + 7) // 8)
    for e in es:
        b[e >> 3] |= 1 << (e & 7)
    return int.from_bytes(bytes(b), "little")


def recon_cols(G, rc, A1, A2, Es, execs):
    """Columns of the reconstruction inputs over the executions (i, Z1, ones): A1 = A(z1), A2 = A(z1 + E(i))."""
    E = len(execs)
    mask = (1 << E) - 1
    lists = {lit[0]: [] for lit in A1 + A2 + Es}
    expect = []
    for e, (i, Z1, ones) in enumerate(execs):
        sup = set(G.support(i))
        Z2 = set(Z1) ^ sup
        for j in answers_sparse(G, ones, Z1):
            lists[A1[j][0]].append(e)
        for j in answers_sparse(G, ones, Z2):
            lists[A2[j][0]].append(e)
        for j in sup:
            lists[Es[j][0]].append(e)
        if i in ones:
            expect.append(e)
    cols = {nid: _col(es, E) for nid, es in lists.items()}
    return cols, mask, _col(expect, E)


# ============================================================================ tests (proof.md section 4.6)
SMALL = [layout(k, beta, T) for (k, beta, T) in [
    (3, 2, 1),      # the 4x4x4 cube: every group in every block (no index decoder)
    (4, 2, 2),      # groups 0 and 1 in both blocks
    (4, 1, 4),      # the smallest beta = 1 layout in the range
    (5, 1, 5),
    (5, 1, 7),
    (5, 1, 10),
    (6, 1, 11),
    (6, 1, 17),
    (4, 2, 3),
    (4, 2, 4),
    (5, 2, 6),
    (5, 2, 9),
    (6, 2, 12),
    (7, 1, 23),
    (7, 1, 35),
    (3, 3, 1),      # the 8x8x8 cube (offsets of 3 bits, no index decoder)
    (4, 3, 2),      # offsets of 3 bits with a one-wire block decoder
]]


def test_edec():
    """EDEC alone: function on every input for b <= 10 (e free, and e = True), exhaustive replacement scan for b <= 6;
    the inside variant on inputs with v = 0 whenever e = 0."""
    checked = 0
    for b in range(1, 11):
        for mode in ("free", "true", "inside"):
            c = Circuit()
            bits = [c.input() for _ in range(b)]
            e = True if mode == "true" else c.input()
            outs = den(c, bits, e, inside=(mode == "inside"))
            ins = bits + ([] if e is True else [e])
            asg = []
            for v in range(1 << b):
                for ev in ((1,) if e is True else (0, 1)):
                    if mode == "inside" and ev == 0 and v != 0:
                        continue
                    asg.append(tuple((v >> j) & 1 for j in range(b)) + (() if e is True else (ev,)))
            cols, mask = _columns(ins, asg)
            ov = c.evaluate_sliced(cols, outs, mask)
            for u in range(1 << b):
                want = sum(1 << q for q, a in enumerate(asg)
                           if sum(a[j] << j for j in range(b)) == u and (e is True or a[b]))
                assert ov[u] == want, ("EDEC function", b, mode, u)
            if b <= 6:
                assert not scan_single_gate(c, cols, mask, outs), ("removable EDEC gate", b, mode)
            checked += len(asg)
    return checked


def test_small_client():
    """Small layouts.  Functions, exactly: the query function for every valid index and all coins (test_query_exact,
    as polynomials in the coins) and the reconstruction polynomial over all inputs (test_recon_exact); with
    test_answer_exact these prove output = x_i for every (x, i, z).  No-padding: every output literal is positive
    (no NOT gate is needed) and q2, E are gates; the BDD certificate of the index-only wires; single-gate replacement
    scans (witnesses) of QUERY over executions (every coin vector when n0 2^m <= 3 10^5, else 4 per index) and of
    RECON over real executions (the families of section 4.6 plus 1000 random ones)."""
    rng = random.Random(3)
    checked = 0
    for betas, blocks in SMALL:
        G = Geometry(betas, blocks)
        c, idx, z, q1, q2, E = build_query(G)
        outs = q1 + q2 + E
        c._n0 = G.n0
        assert all(not l[1] for l in outs) and all(c.nodes[l[0]][0] == "g" for l in q2 + E), ("output literals", betas)
        checked += distinct_index_wires(c, idx, c.reachable(outs))
        if G.n0 << G.m <= 300000:
            asg = [tuple((i >> j) & 1 for j in range(G.ell)) + tuple((zv >> u) & 1 for u in range(G.m))
                   for i in range(G.n0) for zv in range(1 << G.m)]
        else:
            asg = [tuple((i >> j) & 1 for j in range(G.ell)) + tuple(rng.getrandbits(1) for u in range(G.m))
                   for i in range(G.n0) for _ in range(4)]
        cols, mask = _columns(idx + z, asg)
        ov = c.evaluate_sliced(cols, outs, mask)
        for j in range(G.m):
            w1 = w2 = 0
            for e, a in enumerate(asg):
                i = sum(a[q] << q for q in range(G.ell))
                zj = a[G.ell + j]
                w1 |= zj << e
                w2 |= (zj ^ (1 if j in G.support(i) else 0)) << e
            assert ov[j] == w1 and ov[G.m + j] == w2 and ov[2 * G.m + j] == w1 ^ w2, ("query function", betas, j)
        assert not scan_single_gate(c, cols, mask, outs), ("removable query gate", betas)
        checked += len(asg)
        checked += test_query_exact(G, c, idx, z, q1, q2, E)
        rc, A1, A2, Es, rout = build_reconstruct(G)
        checked += test_recon_exact(G, rc, A1, A2, Es, rout)
        # witness executions for the replacement scan of RECON (the function is checked exactly above)
        execs = recon_execs(G, rng, 4)
        execs += [(rng.randrange(G.n0), frozenset(u for u in range(G.m) if rng.getrandbits(1)),
                   [p for p in range(G.n0) if rng.getrandbits(1)]) for _ in range(1000)]
        cols, mask, expect = recon_cols(G, rc, A1, A2, Es, execs)
        assert rc.evaluate_sliced(cols, [rout], mask)[0] == expect, ("protocol output", betas)
        assert not scan_single_gate(rc, cols, mask, [rout]), ("removable reconstruction gate", betas)
        checked += len(execs)
        assert (c.count(outs)[0], rc.count([rout])[0]) == client_counts(G)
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
    """Answer circuit with read nodes at the small layouts: gate count = GA_formula and R = ceil(n0 / w) reads;
    exact polynomial identity of every output over all queries and databases (test_answer_exact), the protocol
    identity of section 2 as polynomials for every index; exhaustive replacement scan over every query and
    database when m + n0 <= 16, and over 4000 random (query, database) pairs otherwise (witnesses)."""
    rng = random.Random(9)
    checked = 0
    for betas, blocks in SMALL:
        G = Geometry(betas, blocks)
        N = -(-G.n0 // W)
        ac, aq, _, aout = build_answer(G, with_reads=True)
        g, rd = ac.count(aout)
        assert g == GA_formula(G) and rd == N, ("GA", betas, g, GA_formula(G), rd)
        checked += test_answer_exact(G)
        checked += test_answer_distinct(G)
        sc, sq, sx, sout = build_answer(G, with_reads=False)
        assert sc.count(sout)[0] == g
        if G.m + G.n0 <= 16:
            asg = [tuple((qv >> u) & 1 for u in range(G.m)) + tuple((xv >> p) & 1 for p in range(G.n0))
                   for qv in range(1 << G.m) for xv in range(1 << G.n0)]
        else:
            asg = [tuple(rng.getrandbits(1) for u in range(G.m + G.n0)) for _ in range(4000)]
        cols, mask = _columns(sq + sx, asg)
        assert not fault_scan(sc, cols, mask, sout), ("removable answer gate", betas)
        checked += len(asg)
    return checked


def test_answer_reads():
    """Answer circuit with read nodes: (k, beta, T) = (3, 5, 1) (one block, n0 = w, R = 1) and (4, 5, 2)
    (n0 = 2w, R = 2): counts, and the exact polynomial identity of every output (test_answer_exact)."""
    checked = 0
    for (k, beta, T) in ((3, 5, 1), (4, 5, 2)):
        G = Geometry(*layout(k, beta, T))
        N = -(-G.n0 // W)
        ac, aq, _, aout = build_answer(G, with_reads=True)
        g, rd = ac.count(aout)
        assert g == GA_formula(G) and rd == N, ("GA reads", k, g, rd)
        checked += test_answer_exact(G, identity=False)
    return checked


def test_rdec():
    """RDEC(M) alone: count = F(M) for M < 3000 and every decoder size of the listed points; function on every
    valid input for M <= 1100; exhaustive replacement scan for M <= 130."""
    checked = 0
    sizes = set(range(1, 3000))
    for K in GRID_K:
        for (k, beta, T) in listed_params(K):
            sizes.add(T - 1)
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


def test_listed(only=None):
    """At every listed layout: the client circuits are built and counted (= point()); the BDD distinctness
    certificate of the index-only wires of the query circuit; the EXACT query function over all n0 indices and all
    coins (test_query_bdd); the single-gate replacement scan of the query circuit over sampled valid executions
    (every gate witnessed); the EXACT reconstruction polynomial (test_recon_exact); the reconstruction output = x_i
    on the real-execution families of section 4.6 and the replacement scan over them (every gate witnessed); the
    server count summed term by term."""
    checked = 0
    for (K, jp) in [(K, jp) for K in GRID_K for jp in range(len(LISTED[K]))]:
        if only is not None and (K, jp) not in only:
            continue
        G = listed_geometry(K, jp)
        k = (K, jp)
        rng = random.Random(100 + 10 * K + jp)
        c, idx, z, q1, q2, E = build_query(G)
        outs = q1 + q2 + E
        c._n0 = G.n0
        assert all(not l[1] for l in outs) and all(c.nodes[l[0]][0] == "g" for l in q2 + E), ("output literals", k)
        checked += distinct_index_wires(c, idx, c.reachable(outs))
        ex = query_execs(G, rng, 4 if G.T <= 100 else 1)
        for t in range(G.T):
            b = G.blocks[t]
            ex.append(G.index_of(t, [0, 0, 0]))
            ex.append(G.index_of(t, [G.sizes[g] - 1 for g in b]))
        cols, mask = query_cols(G, c, idx, z, ex, rng)
        ev = c.evaluate_sliced(cols, E, mask)
        for j in range(G.m):
            assert ev[j] == sum(1 << e for e, i in enumerate(ex) if j in G.support(i)), ("E", k, j)
        assert not fault_scan(c, cols, mask, outs), ("unwitnessed query gate", k)
        checked += len(ex)
        checked += test_query_bdd(G, c, idx, z, q1, q2, E)
        rc, A1, A2, Es, rout = build_reconstruct(G)
        checked += test_recon_exact(G, rc, A1, A2, Es, rout)
        execs = recon_execs(G, rng, 4 if G.T <= 100 else 1)
        cols, mask, expect = recon_cols(G, rc, A1, A2, Es, execs)
        nexec = len(execs)
        del execs
        assert rc.evaluate_sliced(cols, [rout], mask)[0] == expect, ("protocol output", k)
        assert rc.count([rout])[0] == 3 * G.m - 1
        assert not fault_scan(rc, cols, mask, [rout]), ("unwitnessed reconstruction gate", k)
        checked += nexec
        p = point(K, jp)
        assert (c.count(outs)[0], rc.count([rout])[0]) == (p["GQ"], p["GR"])
        # server count term by term
        s = G.sizes
        rows = sum(s[b[0]] * s[b[1]] * (2 * s[b[2]] - 1) for b in G.blocks)
        p2 = sum(s[b[1]] * (2 * s[b[0]] - 1) for b in G.blocks)
        p3 = sum(s[b[0]] * (2 * s[b[1]] - 1) for b in G.blocks)
        masks = sum(s[min(q)] * s[max(q)] for q in G.pairs)
        p1 = sum(s[b[2]] * (2 * s[b[0]] * s[b[1]] - 1) for b in G.blocks)
        acc = sum((G.cnt[g] - 1) * s[g] for g in range(G.k))
        assert rows + p2 + p3 + masks + p1 + acc == p["servers"][0]["GA"], ("GA direct", k)
    return checked


# ============================================================================ listed points (proof.md section 6)
GRID_K = [9]
LISTED = {9: [(16, 7), (9, 8)]}     # (k, beta) per grid size; T = ceil(10^K / 2^(3 beta))


def listed_params(K):
    out = []
    for (k, beta) in LISTED[K]:
        T = -(-10 ** K // (1 << (3 * beta)))
        out.append((k, beta, T))
    return out


def listed_geometry(K, j=0):
    return Geometry(*layout(*listed_params(K)[j]))


def point_of(G, label):
    gq, gr = client_counts(G)
    server = dict(S=G.n0, R=-(-G.n0 // W), B=-(-G.n0 // W), U=G.n0, GA=GA_formula(G), GP=0, Cq=G.m, Ca=G.m)
    return dict(family="triple-cube", variant="tc", label=label, n0=G.n0,
                params=dict(betas=list(G.betas), blocks=[list(b) for b in G.blocks]),
                servers=[dict(server), dict(server)], GQ=gq, GR=gr, kc="perfect", kp="perfect")


def point(K, j=0):
    k, beta, T = listed_params(K)[j]
    return point_of(listed_geometry(K, j), "tc1e%d_k%d_b%d_T%d" % (K, k, beta, T))


def scores(p):
    s = p["servers"]
    return dict(W=max(W * x["R"] + x["GA"] for x in s), S=max(x["S"] for x in s),
                C=max(x["Cq"] + x["Ca"] for x in s), L=p["GQ"] + p["GR"],
                P=max(x["S"] + x["GP"] for x in s))


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(K, j) for K in GRID_K for j in range(len(LISTED[K]))]


def client_test():
    return test_rdec() + test_edec() + test_small_client()


def server_test():
    return test_answer() + test_answer_reads() + test_listed(only=[(9, 0)])


def small_case_test():
    """Both client test groups and the server tests (the modes split them for the 120 s limit)."""
    return client_test() + server_test() + test_listed()


def _cdp1(p, k):
    s1, s2 = p["servers"]
    keys = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    return {"id": p["label"], "n0": str(p["n0"]),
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
    elif mode == "listed_test":
        checked = test_listed(only=[(9, 1)])
        k = int(req.get("k", 9))
        pts = [point(k, j) for j in range(len(LISTED.get(k, [])))]
        print(json.dumps({"mode": mode, "passed": True, "checked": checked, "k": k,
                          "pts": [_cdp1(p, k) for p in pts],
                          "headline_scores": {kk: str(v) for kk, v in scores(pts[0]).items()} if pts else {}}))
    elif mode == "server_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": server_test()}))
    elif mode == "small_case_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": small_case_test()}))
    elif mode == "size":
        k = int(req["k"])
        if k not in GRID_K:
            print(json.dumps({"mode": "size", "k": k, "count": 0, "pts": []}))
            return
        pts = [point(k, j) for j in range(len(LISTED[k]))]
        print(json.dumps({"mode": "size", "k": k, "count": len(pts), "pts": [_cdp1(p, k) for p in pts],
                          "headline_scores": {kk: str(v) for kk, v in scores(pts[0]).items()}}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
