"""Cost script for proof.md: two-server PIR from a grouped cubic client and group-aligned precomputed servers.

Standard-library Python, exact integers, deterministic. Theorem package; listed instances at n = 10^9.

Run:
  echo '{"mode": "small_case_test", "k": 9, "part": 0}' | python3 -I -B costs.py   (client, servers, protocol)
  echo '{"mode": "small_case_test", "k": 9, "part": 1}' | python3 -I -B costs.py   (composed server scans)
  echo '{"mode": "size", "k": 9, "part": 0}' | python3 -I -B costs.py              (all listed native points)

Sections:
  1. The challenge's reference circuit builder, verbatim (checkers/reference_circuits.py of the challenge package);
     every circuit below is built with its Circuit class (constant folding, identical-gate merging).
  2. Client builder helpers (procedure-defined counts): combinadic triple unranking, NOT-free one-hot decoders,
     NOT absorption and the valid-domain sweep of the group-role flag circuit.
  3. Scheme parameters and the striped block layout.
  4. The client query circuit, built in full at every listed point (procedure-defined G_Q).
  5. The reconstruction circuit, built in full at every listed point (G_R = 3m - 1).
  6. The servers: S, R, B, U, G_A, G_P, C_q, C_a in closed form (proof.md section 4.2).
  7. Whole server and preprocessing circuits, built by small_case_test at small parameters and checked against
     the closed forms of section 6 and, exhaustively, against the function they must compute.
  8. The listed native points of this package.
  9. small_case_test() and the stdin/stdout JSON entry point.
"""

import json
import random
import sys
import time
import types
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations, product
from math import comb, prod

# =====================================================================================================================
# 1. Reference circuit builder (verbatim copy of the challenge's checkers/reference_circuits.py)
# =====================================================================================================================

_REFERENCE_CIRCUITS = r'''"""Reference circuits whose exact gate counts the conversions charge to the client (rules.md section 5).

Model (rules.md section 3): a gate is any function of at most two input bits with one output bit and costs 1;
wires, fan-out and constants are free. The builder folds constants and merges identical gates, so the count is
the size of the circuit actually built. Every circuit is checked by simulation in tests/test_reference_circuits.py.

  D(n, m): from an index i < 2^l (l = bit length of n - 1), output floor(i / m) and i mod m.
  E(n, m): from an index i < 2^l, output (i - m) mod 2^l and the bit [i >= m].
  M(k, l): from k strings of l bits and a binary index t < k, output string t.   Size 3 (k - 1) l.

Standard library only; exact integers.
"""

ZERO, ONE = -1, -2          # constant nodes


class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
        self.memo = {}
        self.inputs = []

    # ----- construction -------------------------------------------------------------------------------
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
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        """table: 4-bit integer, bit (2*x + y) is f(x, y)."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:                  # reduce to a function of one wire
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
        # Fold complementary inputs (x, NOT x) or (NOT x, x) to the single-wire function of x (reviewer dry-run F3 fix)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)        # a = NOT x, b = x
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)        # a = x, b = NOT x
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:                                       # canonical order: swap arguments
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):   # depends on one argument only
            if table == 0b1100: return a                          # f = x
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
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
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    # ----- measurement ----------------------------------------------------------------------------------
    def size(self, outputs):
        """Gates reachable from the outputs (unused gates are not part of the circuit)."""
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
            elif node[0] == "not":
                val[i] = 1 - val[node[1]]
        return [val[o] for o in outputs]


def bits_of(value, width):
    return [(value >> p) & 1 for p in range(width)]          # least significant first


def from_bits(bits):
    return sum(b << p for p, b in enumerate(bits))


def add_constant(c, x, const, width):
    """x (list of wires, LSB first) + const mod 2^width; returns (sum wires, carry out wire)."""
    carry, out = ZERO, []
    for p in range(width):
        k = (const >> p) & 1
        xp = x[p] if p < len(x) else ZERO
        if k == 0:
            out.append(c.XOR(xp, carry)); carry = c.AND(xp, carry)
        else:
            out.append(c.XNOR(xp, carry)); carry = c.OR(xp, carry)
    return out, carry


def divmod_constant(c, x, m):
    """Range-aware carry-delta restoring long division of x (wires, LSB first) by constant m >= 1.

    Output-level single-gate ODC-irredundant under {0, 1, a, ~a, b, ~b} (and zero absorbable NOTs)
    BY CONSTRUCTION over the full 2^len(x) domain for every len(x) >= 1 and m >= 1:
      - Strips trailing 2^k factor of m (wire-only).
      - For odd m_odd >= 3 with d = (m_odd - 1).bit_length(), each active step j uses the carry chain
        for xv + (2^w - m_odd) to produce ge = [xv >= m_odd] = q[j] and updates the remainder via
        the algebraic cancellation MUX(ge, xv[p], xv[p] ^ neg[p] ^ c_{p-1}) = xv[p] ^ (ge & (neg[p] ^ c_{p-1})),
        simplifying to xv[p] ^ ge at p = 0, at p >= (xmax - m_odd).bit_length() on the first active step,
        and at p = d - 1 on non-final steps (j > 0) whenever 3 * m_odd <= 2^(d + 1).
    Returns (quotient wires, remainder wires), quotient of len(x) bits, remainder of bit_length(m - 1) bits.
    Exact closed form D(n, m) for l = index_width(n), k = v_2(m), m_odd = m >> k, lh = l - k,
    d = (m_odd - 1).bit_length():
      0 if (m_odd == 1 or lh < d) else
      (2*d - 1 + max(0, ((1 << d) - 1 - m_odd).bit_length() - 1))
      + (lh - d) * (3*d - 1) - max(0, lh - d - 1) * int(3 * m_odd <= (1 << (d + 1))).
    """
    l = len(x)
    k = (m & -m).bit_length() - 1
    m_odd = m >> k
    if m_odd == 1:                                            # power of two: wiring only
        return x[k:] + [ZERO] * k, x[:k]
    if l <= k:
        return [ZERO] * l, x + [ZERO] * (k - l)
    x_hi = x[k:]
    lh = len(x_hi)
    d = (m_odd - 1).bit_length()
    small_m = (3 * m_odd <= (1 << (d + 1)))
    r, rmax = [], 0                                           # partial remainder wires and upper bound
    q_hi = [ZERO] * lh
    for j in range(lh - 1, -1, -1):
        xv = [x_hi[j]] + r                                    # 2R + x_j
        xmax = 2 * rmax + 1
        if xmax < m_odd:                                      # cannot reach m_odd yet: q_j = 0
            r, rmax = xv, xmax
            continue
        w_diff = (xmax - m_odd).bit_length()
        w_xv = len(xv)
        neg_w = (1 << w_xv) - m_odd                           # carry out of bit w_xv - 1 is [xv >= m_odd]
        carry = ZERO
        carries = [ZERO] * w_xv
        for p in range(w_xv):
            carries[p] = carry
            kb = (neg_w >> p) & 1
            xp = xv[p]
            carry = c.AND(xp, carry) if kb == 0 else c.OR(xp, carry)
        ge = carry
        q_hi[j] = ge
        new_r = []
        for p in range(d):
            if p == 0 or p >= w_diff or (j > 0 and p == d - 1 and small_m):
                new_r.append(c.XOR(xv[p], ge))
            else:
                kb = (neg_w >> p) & 1
                cp = carries[p]
                # ge & (~cp) is table 0b0100; ge & cp is table 0b1000
                delta = c.gate(0b0100 if kb else 0b1000, ge, cp)
                new_r.append(c.XOR(xv[p], delta))
        r = new_r
        rmax = m_odd - 1
    r = r + [ZERO] * (d - len(r))
    return q_hi + [ZERO] * k, x[:k] + r[:d]


def index_width(n):
    return max(1, (n - 1).bit_length())


def D(n, m):
    """Gates to compute floor(i / m) and i mod m for i < 2^index_width(n)."""
    c = Circuit()
    x = [c.input() for _ in range(index_width(n))]
    q, r = divmod_constant(c, x, m)
    return c.size(q + r)


def E(n, m):
    """Gates to compute (i - m) mod 2^l and [i >= m] for i < 2^l, l = index_width(n)."""
    c = Circuit()
    l = index_width(n)
    x = [c.input() for _ in range(l)]
    out, ge = add_constant(c, x, (1 << l) - (m % (1 << l)), l)
    if m >= (1 << l):
        ge = ZERO
    elif m == 0:
        ge = ONE
    return c.size(out + [ge])


def M(k, l):
    """Gates to select one of k strings of l bits by a binary index: a tree of k - 1 multiplexers per bit."""
    return 3 * (k - 1) * l


def build_mux_tree(c, strings, t):
    """Reference construction for M: select strings[t] using index wires t (LSB first)."""
    items = list(strings)
    level = 0
    while len(items) > 1:
        nxt = []
        for a in range(0, len(items) - 1, 2):
            nxt.append([c.MUX(t[level], u, v) for u, v in zip(items[a], items[a + 1])])
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


if __name__ == "__main__":
    for n, m in [(10 ** 9, 999_999), (10 ** 12, 2 ** 20), (10 ** 18, 10 ** 9 + 7), (10 ** 24, 52_860_229_080),
                 (10 ** 24, 3)]:
        print(f"D(1e{len(str(n)) - 1}, {m}) = {D(n, m)}   E = {E(n, m)}")
'''

rc = types.ModuleType('reference_circuits')
exec(compile(_REFERENCE_CIRCUITS, 'reference_circuits.py', 'exec'), rc.__dict__)


# =====================================================================================================================
# 2. Client builder helpers: combinadic triple unranking, one-hot decoders, NOT absorption, valid-domain sweep
# =====================================================================================================================

MOVED = [[sum(((table >> 2 * (x ^ na) + (y ^ nb) & 1) << 2 * x + y for x in (0, 1) for y in (0, 1))) for na in (0, 1) for nb in (0, 1)] for table in range(16)]


SWAPPED = [sum(((table >> 2 * y + x & 1) << 2 * x + y for x in (0, 1) for y in (0, 1))) for table in range(16)]


def width(count):
    return (count - 1).bit_length()


def absorb(rc, circuit, outputs, negated_outputs_free=False):
    """Rebuild `circuit` with every NOT absorbed into its consuming two-input gates, complementary inputs (x,
    NOT x) folded, two-level folds f(a, g(a, y)) -> h(a, y) and f(g1(x, y), g2(x, y)) -> h(x, y), and one node
    per gate up to output polarity. Returns (new circuit, output literals or wires, live gate count)."""
    new = rc.Circuit()
    image = {rc.ZERO: (rc.ZERO, 0), rc.ONE: (rc.ONE, 0)}

    def emit(table, a, na, b, nb):
        while True:
            moved = MOVED[table][2 * na + nb]
            if a < 0 or b < 0 or a == b:
                if a < 0 and b < 0:
                    va = 0 if a == rc.ZERO else 1
                    vb = 0 if b == rc.ZERO else 1
                    return (rc.ONE if moved >> 2 * va + vb & 1 else rc.ZERO, 0)
                if a < 0:
                    va = 0 if a == rc.ZERO else 1
                    g0, g1 = (moved >> 2 * va & 1, moved >> 2 * va + 1 & 1)
                    w = b
                elif b < 0:
                    vb = 0 if b == rc.ZERO else 1
                    g0, g1 = (moved >> vb & 1, moved >> 2 + vb & 1)
                    w = a
                else:
                    g0, g1 = (moved & 1, moved >> 3 & 1)
                    w = a
                if g0 == g1:
                    return (rc.ONE if g0 else rc.ZERO, 0)
                return (w, 0) if (g0, g1) == (0, 1) else (w, 1)
            if a > b:
                a, b, moved = (b, a, SWAPPED[moved])
            if moved == 0:
                return (rc.ZERO, 0)
            if moved == 15:
                return (rc.ONE, 0)
            if moved == 12:
                return (a, 0)
            if moved == 3:
                return (a, 1)
            if moved == 10:
                return (b, 0)
            if moved == 5:
                return (b, 1)
            na_nd, nb_nd = (new.nodes[a], new.nodes[b])
            if na_nd[0] == 'g' and nb_nd[0] == 'g' and (na_nd[2] == nb_nd[2]) and (na_nd[3] == nb_nd[3]):
                ta, tb, x, y = (na_nd[1], nb_nd[1], na_nd[2], na_nd[3])
                t_new = sum(((moved >> 2 * (ta >> k & 1) + (tb >> k & 1) & 1) << k for k in range(4)))
                table, a, na, b, nb = (t_new, x, 0, y, 0)
                continue
            if nb_nd[0] == 'g' and (a == nb_nd[2] or a == nb_nd[3]):
                tb, x, y = (nb_nd[1], nb_nd[2], nb_nd[3])
                if a == x:
                    t_new = sum(((moved >> 2 * xv + (tb >> 2 * xv + yv & 1) & 1) << 2 * xv + yv for xv in (0, 1) for yv in (0, 1)))
                else:
                    t_new = sum(((moved >> 2 * yv + (tb >> 2 * xv + yv & 1) & 1) << 2 * xv + yv for xv in (0, 1) for yv in (0, 1)))
                table, a, na, b, nb = (t_new, x, 0, y, 0)
                continue
            if na_nd[0] == 'g' and (b == na_nd[2] or b == na_nd[3]):
                ta, x, y = (na_nd[1], na_nd[2], na_nd[3])
                if b == x:
                    t_new = sum(((moved >> 2 * (ta >> 2 * xv + yv & 1) + xv & 1) << 2 * xv + yv for xv in (0, 1) for yv in (0, 1)))
                else:
                    t_new = sum(((moved >> 2 * (ta >> 2 * xv + yv & 1) + yv & 1) << 2 * xv + yv for xv in (0, 1) for yv in (0, 1)))
                table, a, na, b, nb = (t_new, x, 0, y, 0)
                continue
            out_neg = 0
            if moved & 1:
                moved ^= 15
                out_neg = 1
            key = ('g', moved, a, b)
            if key not in new.memo:
                new.nodes.append(key)
                new.memo[key] = len(new.nodes) - 1
            return (new.memo[key], out_neg)
    for index, node in enumerate(circuit.nodes):
        if node[0] == 'in':
            image[index] = (new.input(), 0)
        elif node[0] == 'not':
            wire, negated = image[node[1]]
            image[index] = (wire, 1 - negated)
        else:
            table, left, right = node[1:]
            (a, na), (b, nb) = (image[left], image[right])
            image[index] = emit(table, a, na, b, nb)
    wires = []
    for wire in outputs:
        target, negated = image[wire]
        wires.append((target, negated) if negated_outputs_free else new.NOT(target) if negated else target)
    live = [w[0] if negated_outputs_free else w for w in wires]
    return (new, wires, new.size(live))


SWEEP_LIMIT = 270000    # flag circuits with C(h, 3) <= SWEEP_LIMIT are swept over every valid rank


PRUNE_LIMIT = 50000     # ... and, if C(h, 3) <= PRUNE_LIMIT, also pruned by prune_odc_valid


def _eval_g_mask(t, a, b_, mask):
    out = 0
    if t & 1:
        out |= ~a & ~b_
    if t & 2:
        out |= ~a & b_
    if t & 4:
        out |= a & ~b_
    if t & 8:
        out |= a & b_
    return out & mask


def prune_odc_valid(rc, circuit, out_lits, capacity, n_in):
    """Fixed-point single-gate pruning over the valid inputs [0, capacity): repeatedly replace any gate whose
    replacement by one of {0, 1, a, NOT a, b, NOT b} leaves every output unchanged on every valid input, absorb
    polarities, drop dead gates, until a full sweep finds no such gate. Returns (new circuit, output literals,
    live size)."""
    mask = (1 << capacity) - 1
    in_cols = []
    for b in range(n_in):
        period = 1 << b + 1
        if period >= capacity:
            mm = (1 << max(0, capacity - (1 << b))) - 1 << (1 << b) if capacity > 1 << b else 0
        else:
            pat = (1 << (1 << b)) - 1 << (1 << b)
            plen = period
            while plen < capacity:
                pat |= pat << plen
                plen <<= 1
            mm = pat & mask
        in_cols.append(mm)
    use_pre = capacity > 256
    if use_pre:
        pre_set = set(range(64)) | set(range(capacity - 64, capacity))
        h = 1234567
        while len(pre_set) < 256:
            h = h * 1103515245 + 12345 & 2147483647
            pre_set.add(h % capacity)
        pre_idx = sorted(pre_set)
        pre_mask = (1 << len(pre_idx)) - 1
        pre_cols = []
        for b in range(n_in):
            col = 0
            for si, iv in enumerate(pre_idx):
                if iv >> b & 1:
                    col |= 1 << si
            pre_cols.append(col)

    def rebuild_with_sub(c_in, cur_lits, repl_map):
        nc = rc.Circuit()
        ns = [nc.input() for _ in range(n_in)]
        ZERO_L, ONE_L = ((rc.ZERO, 0), (rc.ZERO, 1))

        def emit_g(tbl, a_lit, b_lit):
            wa, na = a_lit
            wb, nb = b_lit
            tbl = MOVED[tbl][2 * na + nb]
            if wa == rc.ZERO and wb == rc.ZERO:
                return ONE_L if tbl & 1 else ZERO_L
            if wa == rc.ZERO:
                g0, g1 = (tbl & 1, tbl >> 1 & 1)
                return (ONE_L if g0 else ZERO_L) if g0 == g1 else (wb, 0) if (g0, g1) == (0, 1) else (wb, 1)
            if wb == rc.ZERO:
                g0, g1 = (tbl & 1, tbl >> 2 & 1)
                return (ONE_L if g0 else ZERO_L) if g0 == g1 else (wa, 0) if (g0, g1) == (0, 1) else (wa, 1)
            if wa == wb:
                g0, g1 = (tbl & 1, tbl >> 3 & 1)
                return (ONE_L if g0 else ZERO_L) if g0 == g1 else (wa, 0) if (g0, g1) == (0, 1) else (wa, 1)
            if wa > wb:
                wa, wb = (wb, wa)
                tbl = SWAPPED[tbl]
            if tbl == 0:
                return ZERO_L
            if tbl == 15:
                return ONE_L
            if tbl == 12:
                return (wa, 0)
            if tbl == 3:
                return (wa, 1)
            if tbl == 10:
                return (wb, 0)
            if tbl == 5:
                return (wb, 1)
            if tbl & 1:
                return (nc.gate(tbl ^ 15, wa, wb), 1)
            return (nc.gate(tbl, wa, wb), 0)
        img = {rc.ZERO: ZERO_L, rc.ONE: ONE_L}
        in_i = 0
        for idx, nd in enumerate(c_in.nodes):
            if idx in repl_map:
                rw, rn = repl_map[idx]
                tw, tn = img[rw]
                img[idx] = (tw, tn ^ rn)
                continue
            if nd[0] == 'in':
                img[idx] = (ns[in_i], 0)
                in_i += 1
            elif nd[0] == 'not':
                tw, tn = img[nd[1]]
                img[idx] = (tw, 1 ^ tn)
            else:
                img[idx] = emit_g(nd[1], img[nd[2]], img[nd[3]])
        new_outs = [(img[w][0], img[w][1] ^ ng) for w, ng in cur_lits]
        reach = set()
        stk = [w for w, _ in new_outs if w >= 0]
        while stk:
            u = stk.pop()
            if u < 0 or u in reach:
                continue
            reach.add(u)
            nd = nc.nodes[u]
            if nd[0] == 'g':
                stk.extend((nd[2], nd[3]))
        fc = rc.Circuit()
        fs = [fc.input() for _ in range(n_in)]
        fmp = {rc.ZERO: rc.ZERO, rc.ONE: rc.ONE}
        in_i = 0
        for idx, nd in enumerate(nc.nodes):
            if nd[0] == 'in':
                fmp[idx] = fs[in_i]
                in_i += 1
            elif idx not in reach:
                continue
            else:
                fmp[idx] = fc.gate(nd[1], fmp[nd[2]], fmp[nd[3]])
        f_outs = [(fmp[w], ng) for w, ng in new_outs]
        return (fc, f_outs)
    cur_c, cur_outs = rebuild_with_sub(circuit, out_lits, {})
    while True:
        nodes = list(cur_c.nodes)
        n_nodes = len(nodes)
        live_outs = [w for w, _ in cur_outs if w >= 0]
        if n_nodes <= n_in or not live_outs:
            break
        consumers = [[] for _ in range(n_nodes)]
        for idx in range(n_in, n_nodes):
            _, _, a, b_ = nodes[idx]
            consumers[a].append(idx)
            consumers[b_].append(idx)
        desc_sets = [set() for _ in range(n_nodes)]
        for idx in range(n_nodes - 1, n_in - 1, -1):
            ds = set(consumers[idx])
            for ch in consumers[idx]:
                ds |= desc_sets[ch]
            desc_sets[idx] = ds
        val = [0] * n_nodes
        for b in range(n_in):
            val[b] = in_cols[b]
        for idx in range(n_in, n_nodes):
            _, t, a, b_ = nodes[idx]
            val[idx] = _eval_g_mask(t, val[a], val[b_], mask)
        if use_pre:
            pval = [0] * n_nodes
            for b in range(n_in):
                pval[b] = pre_cols[b]
            for idx in range(n_in, n_nodes):
                _, t, a, b_ = nodes[idx]
                pval[idx] = _eval_g_mask(t, pval[a], pval[b_], pre_mask)

        def eval_node_in(nd, arr, msk):
            op = nd[0]
            if op == 'g':
                return _eval_g_mask(nd[1], arr[nd[2]], arr[nd[3]], msk)
            if op == 'w':
                return ~arr[nd[1]] & msk if nd[2] else arr[nd[1]]
            if op == 'c':
                return msk if nd[1] else 0
            return 0
        repl_map = {}
        for g in range(n_nodes - 1, n_in - 1, -1):
            ds = sorted(desc_sets[g])
            routs = [w for w in live_outs if w == g or w in desc_sets[g]]
            _, _, a, b_ = nodes[g]
            if use_pre:
                vg = pval[g]
                mod = {g: ~vg & pre_mask}
                for u in ds:
                    nd = nodes[u]
                    if nd[0] == 'g':
                        nv = _eval_g_mask(nd[1], mod.get(nd[2], pval[nd[2]]), mod.get(nd[3], pval[nd[3]]), pre_mask)
                    elif nd[0] == 'w':
                        uv = mod.get(nd[1], pval[nd[1]])
                        nv = ~uv & pre_mask if nd[2] else uv
                    else:
                        continue
                    if nv != pval[u]:
                        mod[u] = nv
                pobs = 0
                for w in routs:
                    mv = mod.get(w, pval[w])
                    if mv != pval[w]:
                        pobs |= mv ^ pval[w]
                va, vb = (pval[a], pval[b_])
                cands = []
                if vg & pobs == 0:
                    cands.append((rc.ZERO, 0))
                if ~vg & pre_mask & pobs == 0:
                    cands.append((rc.ZERO, 1))
                if (vg ^ va) & pobs == 0:
                    cands.append((a, 0))
                if (vg ^ ~va & pre_mask) & pobs == 0:
                    cands.append((a, 1))
                if (vg ^ vb) & pobs == 0:
                    cands.append((b_, 0))
                if (vg ^ ~vb & pre_mask) & pobs == 0:
                    cands.append((b_, 1))
                if not cands:
                    continue
            else:
                cands = [(rc.ZERO, 0), (rc.ZERO, 1), (a, 0), (a, 1), (b_, 0), (b_, 1)]
            vg = val[g]
            mod = {g: ~vg & mask}
            for u in ds:
                nd = nodes[u]
                if nd[0] == 'g':
                    nv = _eval_g_mask(nd[1], mod.get(nd[2], val[nd[2]]), mod.get(nd[3], val[nd[3]]), mask)
                elif nd[0] == 'w':
                    uv = mod.get(nd[1], val[nd[1]])
                    nv = ~uv & mask if nd[2] else uv
                else:
                    continue
                if nv != val[u]:
                    mod[u] = nv
            obs = 0
            for w in routs:
                mv = mod.get(w, val[w])
                if mv != val[w]:
                    obs |= mv ^ val[w]
            hit = None
            for rw, rn in cands:
                rbits = (mask if rn else 0) if rw == rc.ZERO else ~val[rw] & mask if rn else val[rw]
                if (vg ^ rbits) & obs == 0:
                    hit = (rw, rn, rbits)
                    break
            if hit is not None:
                rw, rn, rbits = hit
                repl_map[g] = (rw, rn)
                nodes[g] = ('c', rn) if rw == rc.ZERO else ('w', rw, rn)
                val[g] = rbits
                for u in ds:
                    val[u] = eval_node_in(nodes[u], val, mask)
                if use_pre:
                    pval[g] = (pre_mask if rn else 0) if rw == rc.ZERO else ~pval[rw] & pre_mask if rn else pval[rw]
                    for u in ds:
                        pval[u] = eval_node_in(nodes[u], pval, pre_mask)
        if not repl_map:
            break
        cur_c, cur_outs = rebuild_with_sub(cur_c, cur_outs, repl_map)
        dedup_val = [0] * len(cur_c.nodes)
        for b in range(n_in):
            dedup_val[b] = in_cols[b]
        by_v = {0: (rc.ZERO, 0), mask: (rc.ZERO, 1)}
        for b in range(n_in):
            by_v.setdefault(in_cols[b], (b, 0))
        dedup_map = {}
        for idx in range(n_in, len(cur_c.nodes)):
            _, t, a, b_ = cur_c.nodes[idx]
            vv = _eval_g_mask(t, dedup_val[a], dedup_val[b_], mask)
            dedup_val[idx] = vv
            if vv in by_v:
                dedup_map[idx] = by_v[vv]
            elif mask ^ vv in by_v:
                pw, pn = by_v[mask ^ vv]
                dedup_map[idx] = (pw, 1 ^ pn)
            else:
                by_v[vv] = (idx, 0)
        if dedup_map:
            cur_c, cur_outs = rebuild_with_sub(cur_c, cur_outs, dedup_map)
    out_negs = {}
    for w, ng in cur_outs:
        if w >= n_in:
            out_negs.setdefault(w, set()).add(ng)
    flip_set = {w for w, ngs in out_negs.items() if ngs == {1} and cur_c.nodes[w][0] == 'g'}
    if flip_set:
        pc = rc.Circuit()
        ps = [pc.input() for _ in range(n_in)]
        pmp = {rc.ZERO: rc.ZERO, rc.ONE: rc.ONE}
        in_i = 0
        for idx, nd in enumerate(cur_c.nodes):
            if nd[0] == 'in':
                pmp[idx] = ps[in_i]
                in_i += 1
            else:
                tbl, a, b_ = (nd[1], nd[2], nd[3])
                na = 1 if a in flip_set else 0
                nb = 1 if b_ in flip_set else 0
                tbl = MOVED[tbl][2 * na + nb]
                if idx in flip_set:
                    tbl ^= 15
                pmp[idx] = pc.gate(tbl, pmp[a], pmp[b_])
        cur_c = pc
        cur_outs = [(pmp[w], 0 if w in flip_set else ng) for w, ng in cur_outs]
    return (cur_c, cur_outs, cur_c.size([w for w, _ in cur_outs if w >= 0]))


def sweep_exact_valid(rc, circuit, outputs, capacity, n_in, negated_outputs_free=True):
    """Rebuild `circuit` over the valid inputs r in [0, capacity) (the first n_in inputs are the bits of r):
    NOTs absorbed, every gate whose truth table on [0, capacity) is constant or equal (up to negation) to an
    earlier wire replaced by that wire; then, if capacity <= PRUNE_LIMIT, prune_odc_valid. Returns (new circuit,
    outputs, live size)."""
    full = (1 << capacity) - 1
    in_masks = []
    for b in range(n_in):
        period = 1 << b + 1
        if period >= capacity:
            mm = (1 << max(0, capacity - (1 << b))) - 1 << (1 << b) if capacity > 1 << b else 0
        else:
            pat = (1 << (1 << b)) - 1 << (1 << b)
            plen = period
            while plen < capacity:
                pat |= pat << plen
                plen <<= 1
            mm = pat & full
        in_masks.append(mm)
    new = rc.Circuit()
    image = {rc.ZERO: (rc.ZERO, 0), rc.ONE: (rc.ONE, 0)}
    tv = {rc.ZERO: 0, rc.ONE: full}
    by_tv = {0: (rc.ZERO, 0), full: (rc.ONE, 0)}
    in_idx = 0
    for idx, node in enumerate(circuit.nodes):
        if node[0] == 'in':
            w = new.input()
            m = in_masks[in_idx]
            in_idx += 1
            tv[w] = m
            if m in by_tv:
                image[idx] = by_tv[m]
            elif full ^ m in by_tv:
                pw, pn = by_tv[full ^ m]
                image[idx] = (pw, 1 - pn)
            else:
                image[idx] = (w, 0)
                by_tv[m] = (w, 0)
        elif node[0] == 'not':
            w, neg = image[node[1]]
            image[idx] = (w, 1 - neg)
        else:
            table, left, right = node[1:]
            (a, na), (b, nb) = (image[left], image[right])
            moved = MOVED[table][2 * na + nb]
            va, vb = (tv[a], tv[b])
            res = 0
            if moved & 1:
                res |= (full ^ va) & (full ^ vb)
            if moved & 2:
                res |= (full ^ va) & vb
            if moved & 4:
                res |= va & (full ^ vb)
            if moved & 8:
                res |= va & vb
            if res in by_tv:
                image[idx] = by_tv[res]
                continue
            if full ^ res in by_tv:
                pw, pn = by_tv[full ^ res]
                image[idx] = (pw, 1 - pn)
                continue
            assert a >= 0 and b >= 0 and (a != b)
            if a > b:
                a, b, moved = (b, a, SWAPPED[moved])
            key = ('g', moved, a, b)
            if key not in new.memo:
                new.nodes.append(key)
                new.memo[key] = len(new.nodes) - 1
            nw = new.memo[key]
            tv[nw] = res
            by_tv[res] = (nw, 0)
            image[idx] = (nw, 0)
    out_lits = [image[wire] for wire in outputs]
    if capacity <= PRUNE_LIMIT and n_in > 0:
        new, out_lits, _ = prune_odc_valid(rc, new, out_lits, capacity, n_in)
    wires = []
    for target, negated in out_lits:
        wires.append((target, negated) if negated_outputs_free else new.NOT(target) if negated else target)
    live = [w[0] if negated_outputs_free else w for w in wires]
    return (new, wires, new.size(live))


def _add_clean(rc, c, a, b, width_out):
    carry = rc.ZERO
    out = []
    for i in range(width_out):
        ai = a[i] if i < len(a) else rc.ZERO
        bi = b[i] if i < len(b) else rc.ZERO
        if ai == rc.ZERO and bi == rc.ZERO:
            out.append(carry)
            carry = rc.ZERO
            continue
        if ai == rc.ZERO:
            ai, bi = (bi, ai)
        if bi == rc.ZERO:
            out.append(c.XOR(ai, carry))
            carry = c.AND(ai, carry)
        elif bi == rc.ONE:
            out.append(c.XNOR(ai, carry))
            carry = c.OR(ai, carry)
        elif ai == rc.ONE:
            out.append(c.XNOR(bi, carry))
            carry = c.OR(bi, carry)
        else:
            half = c.XOR(ai, bi)
            out.append(c.XOR(half, carry))
            if carry == rc.ZERO:
                carry = c.AND(ai, bi)
            else:
                carry = c.XOR(ai, c.AND(half, c.XOR(ai, carry)))
    return (out, carry)


def _add_const_clean(rc, c, a, const, width_out):
    carry = rc.ZERO
    out = []
    for i in range(width_out):
        ai = a[i] if i < len(a) else rc.ZERO
        ci = const >> i & 1
        if ci == 0:
            out.append(c.XOR(ai, carry))
            carry = c.AND(ai, carry)
        else:
            out.append(c.XNOR(ai, carry))
            carry = c.OR(ai, carry)
    return (out, carry)


def _build_swept_delta_deg3(rc, main_c, u_hi_wires, q_lim, step, w_delta):
    k = len(u_hi_wires)
    if q_lim <= 1:
        v = comb(step + 2, 3)
        return [rc.ONE if v >> i & 1 else rc.ZERO for i in range(w_delta)]
    mc = rc.Circuit()
    qw = [mc.input() for _ in range(k)]
    q_sq = [rc.ZERO] * (2 * k)
    for i in range(k):
        term = [rc.ZERO] * (2 * k)
        term[2 * i] = qw[i]
        for j in range(i + 1, k):
            if i + j + 1 < 2 * k:
                term[i + j + 1] = mc.AND(qw[i], qw[j])
        q_sq, _ = _add_clean(rc, mc, q_sq, term, 2 * k)
    b = step.bit_length() - 1
    s1, _ = _add_clean(rc, mc, [rc.ZERO] * (3 * b + 1) + q_sq, [rc.ZERO] * (3 * b) + qw, w_delta)
    s2, _ = _add_clean(rc, mc, s1, [rc.ZERO] * (2 * b + 1) + qw, w_delta)
    out_m, _ = _add_const_clean(rc, mc, s2, comb(step + 2, 3), w_delta)
    clean_m, imgs_m, _ = sweep_exact_valid(rc, mc, out_m, q_lim, k, negated_outputs_free=True)
    wmap = {rc.ZERO: rc.ZERO, rc.ONE: rc.ONE}
    ii = 0
    for idx_m, nd in enumerate(clean_m.nodes):
        if nd[0] == 'in':
            wmap[idx_m] = u_hi_wires[ii]
            ii += 1
        elif nd[0] == 'not':
            wmap[idx_m] = main_c.NOT(wmap[nd[1]])
        else:
            wmap[idx_m] = main_c.gate(nd[1], wmap[nd[2]], wmap[nd[3]])
    return [main_c.NOT(wmap[w]) if ng else wmap[w] for w, ng in imgs_m]


def triple_lengths(variables, capacity):
    """Lengths of the three adjusted digit ranges of triple_digits_clean at the given capacity."""
    last = capacity - comb(variables - 1, 3)
    return (variables - 2, variables - 3 + int(last > comb(variables - 2, 2)), variables - 3 + int(capacity == comb(variables, 3)))


def triple_digits_clean(rc, circuit, rank, variables, capacity=None, prebuilt_out=None, u_by_tv_out=None):
    """Combinadic unranking of a colex rank r in [0, capacity) of 3-subsets of [variables]: returns the adjusted
    digits (g0 - 2, g1 - 1, g2) of r = C(g0, 3) + C(g1, 2) + g2, each as a list of wires (LSB first), with
    negations carried as literals and absorbed (no NOT gate). Defined for a first digit length variables - 2 <=
    8192."""
    if capacity is None:
        capacity = comb(variables, 3)
    lengths = triple_lengths(variables, capacity)
    if lengths[0] <= 8192:
        ZERO_L, ONE_L, lgate = _lit_ops(rc, circuit)

        def lnot(a):
            return (a[0], 1 - a[1])
        coords = []
        cur_rank = [(w, 0) for w in rank]
        for degree, length in ((3, lengths[0]), (2, lengths[1])):
            u_bits = width(length)
            u_val = [ZERO_L] * u_bits
            max_u = 0
            cap_total = capacity if degree == 3 else comb(length + 1, 2)
            use_swept_q = degree == 3
            full_u = (1 << length) - 1 if use_swept_q else 0
            u_tv = {ZERO_L: 0, ONE_L: full_u}
            u_by_tv = {0: ZERO_L, full_u: ONE_L}

            def u_gate(table, a, b):
                ta, tb = (u_tv[a], u_tv[b])
                res = 0
                if table & 1:
                    res |= ~ta & ~tb & full_u
                if table & 2:
                    res |= ~ta & tb & full_u
                if table & 4:
                    res |= ta & ~tb & full_u
                if table & 8:
                    res |= ta & tb & full_u
                if res in u_by_tv:
                    return u_by_tv[res]
                if full_u ^ res in u_by_tv:
                    return lnot(u_by_tv[full_u ^ res])
                lit = lgate(table, a, b)
                u_tv[lit] = res
                u_tv[lnot(lit)] = full_u ^ res
                u_by_tv[res] = lit
                return lit

            def build_shared_delta_deg3(bit, step, q_lim, w_delta):
                q_bits = (q_lim - 1).bit_length()
                if q_bits == 0:
                    val0 = comb(step + 2, 3)
                    return [ONE_L if val0 >> i & 1 else ZERO_L for i in range(w_delta)]
                u_hi = [u_val[bit + 1 + j] if bit + 1 + j < u_bits else ZERO_L for j in range(q_bits)]
                sub = rc.Circuit()
                sub_in = [sub.input() for _ in range(q_bits)]
                sub_out = _build_swept_delta_deg3(rc, sub, sub_in, q_lim, step, w_delta)
                reach = set()
                st = [x for x in sub_out if x >= 0]
                while st:
                    x = st.pop()
                    if x in reach or x < 0:
                        continue
                    reach.add(x)
                    nd = sub.nodes[x]
                    if nd[0] == 'not':
                        st.append(nd[1])
                    elif nd[0] == 'g':
                        st.append(nd[2])
                        st.append(nd[3])
                mp = {rc.ZERO: ZERO_L, rc.ONE: ONE_L}
                in_i = 0
                for idx, nd in enumerate(sub.nodes):
                    if nd[0] == 'in':
                        mp[idx] = u_hi[in_i]
                        in_i += 1
                    elif idx not in reach:
                        continue
                    elif nd[0] == 'not':
                        mp[idx] = lnot(mp[nd[1]])
                    else:
                        mp[idx] = u_gate(nd[1], mp[nd[2]], mp[nd[3]])
                return [mp[x] for x in sub_out]
            prev_d2_a0 = None
            for bit in reversed(range(u_bits)):
                step = 1 << bit
                r_bits = len(cur_rank)
                u_take_max = min(max_u, (length - 1 - step) // (2 * step) * (2 * step)) if length - 1 >= step else -1
                if u_take_max < 0:
                    continue
                q_lim = (length - 1 - step) // (2 * step) + 1
                u_eff = [u_val[j] if 1 << j <= u_take_max else ZERO_L for j in range(u_bits)]
                max_delta = comb(u_take_max + step + degree - 1, degree) - comb(u_take_max + degree - 1, degree)
                w_delta = min(r_bits, max(1, max_delta.bit_length()))
                if degree == 2:
                    cs = comb(step + 1, 2)
                    delta = [ONE_L if cs >> i & 1 else u_eff[i - bit] if i >= bit and i - bit < u_bits else ZERO_L for i in range(w_delta)]
                else:
                    delta = build_shared_delta_deg3(bit, step, q_lim, w_delta)
                delta = (delta + [ZERO_L] * r_bits)[:r_bits]
                if length - 1 >> bit & 1:
                    can_take = ONE_L
                else:
                    q_max = length - 1 >> bit + 1
                    u_at_max = q_max * 2 * step
                    max_r_at_max = cap_total - 1 - comb(u_at_max + degree - 1, degree)
                    if use_swept_q:
                        delta_at_max = sum(((u_tv[d_lit] >> u_at_max & 1) << i for i, d_lit in enumerate(delta)))
                    else:
                        cs = comb(step + 1, 2)
                        delta_at_max = sum(((1 if cs >> i & 1 else u_at_max >> i - bit & 1 if i >= bit and 1 << i - bit <= u_take_max else 0) << i for i in range(w_delta)))
                    if delta_at_max > max_r_at_max:
                        can_take = ONE_L
                    else:
                        at_max = ONE_L
                        for j in range(u_bits - bit - 1):
                            if q_max >> j & 1:
                                at_max = u_gate(8, at_max, u_val[bit + 1 + j]) if use_swept_q else lgate(8, at_max, u_val[bit + 1 + j])
                        can_take = lnot(at_max)
                max_rem_all = max_rem_taken = 0
                for qp in range((length - 1) // step + 1):
                    up = qp * step
                    end_u = min(up + step, length)
                    cap_end = cap_total if end_u == length else comb(end_u + degree - 1, degree)
                    rem = cap_end - 1 - comb(up + degree - 1, degree)
                    if rem > max_rem_all:
                        max_rem_all = rem
                    if qp & 1 and rem > max_rem_taken:
                        max_rem_taken = rem
                keep_r = max(1, max_rem_all.bit_length()) if max_rem_all > 0 else 0
                taken_w = max(1, max_rem_taken.bit_length()) if max_rem_taken > 0 else 0
                if degree == 2 and bit == 1 and cur_rank:
                    prev_d2_a0 = cur_rank[0]
                borrow = ZERO_L
                deltas = []
                for idx_i, (ai, bi) in enumerate(zip(cur_rank, delta)):
                    if degree == 2 and bit == 0 and (idx_i == 1) and (prev_d2_a0 is not None) and (bi == u_val[1]):
                        dlt = lnot(prev_d2_a0)
                    else:
                        dlt = lgate(6, bi, borrow)
                    deltas.append(dlt)
                    if borrow == ZERO_L:
                        borrow = lgate(2, ai, bi)
                    elif bi == ZERO_L:
                        borrow = lgate(2, ai, borrow)
                    elif bi == ONE_L:
                        borrow = lgate(11, ai, borrow)
                    else:
                        uneq = lgate(6, ai, bi)
                        borrow = lgate(6, borrow, lgate(8, uneq, dlt))
                take = lgate(4, can_take, borrow, allow_neg_out=False)
                u_val[bit] = take
                if use_swept_q:
                    tm = sum((1 << u for u in range(length) if u >> bit & 1))
                    u_tv[take] = tm
                    u_tv[lnot(take)] = full_u ^ tm
                    u_by_tv[tm] = take
                max_u = min(max_u + step, length - 1)
                new_r = []
                for i in range(keep_r):
                    if i >= taken_w:
                        can_be_1 = False
                        for q in range(q_lim):
                            u0 = q * 2 * step
                            d0 = comb(u0 + step + degree - 1, degree) - comb(u0 + degree - 1, degree)
                            end_u = min(u0 + 2 * step, length)
                            cap_end = cap_total if end_u == length else comb(end_u + degree - 1, degree)
                            hi0 = cap_end - 1 - comb(u0 + degree - 1, degree)
                            if hi0 >= d0 and _or_range(d0, hi0) >> i & 1:
                                can_be_1 = True
                                break
                        new_r.append(cur_rank[i] if not can_be_1 else lgate(4, cur_rank[i], take, allow_neg_out=degree == 3 or bit > 0))
                    else:
                        new_r.append(lgate(6, cur_rank[i], lgate(8, take, deltas[i]), allow_neg_out=degree == 3 or bit > 0))
                cur_rank = new_r
            if prebuilt_out is not None and degree == 3 and use_swept_q:
                for v in range(length):
                    lit_v = u_by_tv.get(1 << v)
                    if lit_v is not None and lit_v[1] == 0:
                        prebuilt_out[v] = lit_v[0]
            if u_by_tv_out is not None and degree == 3 and use_swept_q:
                u_by_tv_out.update(u_by_tv)
            coords.append([w_id if neg == 0 else circuit.NOT(w_id) for w_id, neg in u_val])
        out_w = width(variables - 2)
        rem_out = [w_id if neg == 0 else circuit.NOT(w_id) for w_id, neg in cur_rank]
        return [(field + [rc.ZERO] * out_w)[:out_w] for field in coords + [rem_out]]
    raise ValueError('triple_digits_clean: the first digit length must be at most 8192')


def finalize_rank_circuit(rc, circuit, outputs, capacity, n_in, negated_outputs_free=True):
    """Finalize a circuit on rank inputs in [0, capacity): sweep_exact_valid if capacity <= SWEEP_LIMIT, else
    absorb."""
    if capacity <= SWEEP_LIMIT:
        return sweep_exact_valid(rc, circuit, outputs, capacity, n_in, negated_outputs_free)
    return absorb(rc, circuit, outputs, negated_outputs_free)


def _or_range(a, b):
    return a if a == b else a | b | (1 << (a ^ b).bit_length()) - 1


def _lit_ops(rc, c):
    ZERO_L, ONE_L = ((rc.ZERO, 0), (rc.ZERO, 1))

    def lgate(table, a, b, allow_neg_out=True):
        wa, na = a
        wb, nb = b
        if na:
            table = MOVED[table][2]
        if nb:
            table = MOVED[table][1]
        if wa == rc.ZERO and wb == rc.ZERO:
            return ONE_L if table & 1 else ZERO_L
        if wa == rc.ZERO:
            g0, g1 = (table & 1, table >> 1 & 1)
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else (wb, 0) if (g0, g1) == (0, 1) else (wb, 1)
        if wb == rc.ZERO:
            g0, g1 = (table & 1, table >> 2 & 1)
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else (wa, 0) if (g0, g1) == (0, 1) else (wa, 1)
        if wa == wb:
            g0, g1 = (table & 1, table >> 3 & 1)
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else (wa, 0) if (g0, g1) == (0, 1) else (wa, 1)
        if wa > wb:
            wa, wb = (wb, wa)
            table = SWAPPED[table]
        if table == 0:
            return ZERO_L
        if table == 15:
            return ONE_L
        if table == 12:
            return (wa, 0)
        if table == 3:
            return (wa, 1)
        if table == 10:
            return (wb, 0)
        if table == 5:
            return (wb, 1)
        if allow_neg_out and table & 1:
            return (c.gate(table ^ 15, wa, wb), 1)
        return (c.gate(table, wa, wb), 0)
    return (ZERO_L, ONE_L, lgate)


def decode_clean_size(count):
    """Gate count of decode_clean(count): 0 (count <= 1), 1 (count 2 or 3), 2 count - 5 (count = 2^k + 1, k >=
    2), else 2 count - 4."""
    if count <= 1:
        return 0
    if count in (2, 3):
        return 1
    if count >= 5 and count - 1 & count - 2 == 0:
        return 2 * count - 5
    return 2 * count - 4


def decode_clean(rc, c, digit, count, prebuilt=None):
    """NOT-free one-hot decoder: outputs [digit == v] for v in [0, count), valid for digit in [0, count);
    decode_clean_size(count) gates (one NOT for count = 2, absorbed by its consumers). `prebuilt` maps values to
    indicator wires already built, which are reused."""
    if count <= 1:
        return [rc.ONE][:count]
    if count == 2:
        return [c.NOT(digit[0]), digit[0]]
    ZERO_L, ONE_L, lgate = _lit_ops(rc, c)
    if count == 3:
        b0, b1 = ((digit[0], 0), (digit[1], 0))
        return [lgate(1, b1, b0, allow_neg_out=False)[0], digit[0], digit[1]]
    w = (count - 1).bit_length()
    h = 1 << w - 1
    r = count - h
    b0, b1 = ((digit[0], 0), (digit[1], 0))
    if w == 2:
        lits = [lgate(1, b1, b0, allow_neg_out=False), lgate(2, b1, b0, allow_neg_out=False), lgate(4, b1, b0, allow_neg_out=False), lgate(8, b1, b0, allow_neg_out=False)]
        return [wi for wi, _ in lits]
    prev = [lgate(1, b1, b0, allow_neg_out=w > 3), lgate(2, b1, b0, allow_neg_out=w > 3), lgate(4, b1, b0, allow_neg_out=w > 3), lgate(8, b1, b0, allow_neg_out=w > 3)]
    for p in range(2, w - 1):
        bp = (digit[p], 0)
        allow_neg = p < w - 2 or r == h
        prev = [lgate(4, f, bp, allow_neg_out=allow_neg) for f in prev] + [lgate(8, f, bp, allow_neg_out=allow_neg) for f in prev]
    bk = (digit[w - 1], 0)
    pb = prebuilt or {}
    lo_out = [(pb[v], 0) if v in pb else lgate(4, prev[v], bk, allow_neg_out=False) for v in range(r)] + prev[r:]
    if r == 1:
        hi_out = [bk]
    else:
        hi_out = [(pb[h + v], 0) if h + v in pb else lgate(8, prev[v], bk, allow_neg_out=False) for v in range(r)]
    return [wi if ng == 0 else c.NOT(wi) for wi, ng in lo_out + hi_out]


# =====================================================================================================================
# 3. Scheme parameters and layout
# =====================================================================================================================

BLOCK = 32768


def ceil_div(value, divisor):
    return -(-value // divisor)


def inputs(circuit, count):
    return [circuit.input() for _ in range(count)]


def xor_sum(circuit, wires):
    """XOR of `wires`, folded left from the constant 0 (the first XOR with 0 costs no gate)."""
    result = rc.ZERO
    for wire in wires:
        result = circuit.XOR(result, wire)
    return result


def classes(length, chunks):
    """Balanced cut of `length` variables into `chunks` chunks: [(width, how many)], wider chunks first."""
    base, extra = divmod(length, chunks)
    assert base >= 1
    return [(base + 1, extra), (base, chunks - extra)] if extra else [(base, chunks)]


def nonsingle(bits):
    """Number of subsets of a `bits`-element set with at least two elements."""
    return (1 << bits) - 1 - bits


def stripes(length, bits, block):
    """Cut a row of `length` columns of a 2^bits-row table into stripes: (columns, low key bits, repeat).

    Full stripes have `block` columns and no low bits. The remainder is cut into power-of-two stripes, largest
    first; a stripe of s columns packs 2^low rows into one block, low = min(bits, width(block // s))."""
    full, tail = divmod(length, block)
    if full:
        yield block, 0, full
    while tail:
        stripe = tail & -tail
        yield stripe, min(bits, width(block // stripe)), 1
        tail -= stripe


class Layout:
    """Storage, reads and selection gates of a set of striped tables (closed forms, section 4.1 of proof.md)."""

    def __init__(self, block):
        self.block = block
        self.storage = self.dynamic = self.static = self.logic = 0
        self.low = 0

    def add(self, length, bits, count):
        if not count or not length:
            return
        self.storage += count * (length << bits)
        for stripe, low, repeat in stripes(length, bits, self.block):
            amount = count * repeat
            if (stripe << low) == self.block:
                self.dynamic += amount
            else:
                self.static += amount * (stripe << low)
            if low:
                self.logic += amount * stripe * ((2 << low) - 1)
            self.low = max(self.low, low)

    def finish(self):
        reads = self.dynamic + ceil_div(self.static, self.block)
        return self.storage, reads, self.dynamic * self.block + self.static, self.logic


def decoder_cost(bits):
    """Gates of hot_flags on `bits` key bits: 0 for bits <= 1, else 2^(bits+1) - 4."""
    return 0 if bits <= 1 else (2 << bits) - 4


def square_split(length):
    low = 1 << (width(length) // 2)
    return low, ceil_div(length, low)


def absorb_nots(circuit, outputs, negated_outputs_free=False, consume=False):
    """Rebuild `circuit` with every NOT pushed into its consumers (any two-input gate absorbs a negated input).
    Returns (new circuit, new output wires, size).

    With negated_outputs_free, an output that comes out negated is left as a negated literal for a consumer gate
    to absorb (its consumers are all gates); otherwise it costs one NOT. With consume, the nodes of `circuit` are
    released while it is copied (memory)."""
    new = rc.Circuit()
    image = [0] * len(circuit.nodes)        # image of node i, packed as 2 * wire + negated (constants are negative)
    nodes = circuit.nodes

    def look(wire):
        code = image[wire] if wire >= 0 else 2 * wire
        return code >> 1, code & 1

    def normal(wire, negated):
        if wire < 0:
            return (rc.ONE if (wire == rc.ZERO) == bool(negated) else rc.ZERO), 0
        node = new.nodes[wire]
        if node[0] == 'not':
            return node[1], 1 - negated
        return wire, negated

    for index in range(len(nodes)):
        node = nodes[index]
        if consume:
            nodes[index] = None
        if node[0] == 'in':
            wire, negated = new.input(), 0
        elif node[0] == 'not':
            wire, negated = look(node[1])
            wire, negated = normal(wire, 1 - negated)
        else:
            table, left, right = node[1:]
            (a, na), (b, nb) = look(left), look(right)
            moved = MOVED[table][2 * na + nb]
            if a < 0 or b < 0 or a == b:
                wire, negated = normal(new.gate(moved, a, b), 0)
            else:
                if a > b:   # the same canonical form as Circuit.gate; a two-input table stays two-input when negated
                    a, b, moved = b, a, SWAPPED[moved]
                key = ('g', moved, a, b)
                if key not in new.memo:
                    new.nodes.append(key)
                    new.memo[key] = len(new.nodes) - 1
                wire, negated = new.memo[key], 0
        image[index] = 2 * wire + negated
    wires = []
    for wire in outputs:
        target, negated = look(wire)
        wires.append((target, negated) if negated_outputs_free else (new.NOT(target) if negated else target))
    live = [w[0] if negated_outputs_free else w for w in wires]
    return new, wires, new.size(live)


# =====================================================================================================================
# 4. The client query circuit (procedure-defined G_Q: built and counted at every listed point)
# =====================================================================================================================

def decode(circuit, digit, count, prebuilt=None):
    assert count >= 2 and len(digit) == width(count)
    return decode_clean(rc, circuit, digit, count, prebuilt=prebuilt)


def grouped_flags(circuit, rank, groups, capacity):
    """Group-role flags: flags[g] lists (role, wire) for every role group g can take; the wire is 1 iff group g
    plays that role in the triple of colex rank `rank` (role 0 = largest group, 1 = middle, 2 = smallest)."""
    prebuilt = {}
    digits = triple_digits_clean(rc, circuit, rank, groups, capacity, prebuilt_out=prebuilt)
    lengths = triple_lengths(groups, capacity)
    flags = [[] for _ in range(groups)]
    for role, (digit, length) in enumerate(zip(digits, lengths)):
        dec = decode(circuit, digit[:width(length)], length, prebuilt=(prebuilt if role == 0 else None))
        for position, flag in enumerate(dec):
            flags[position + 2 - role].append((role, flag))
    return flags


def rewrite_gates(circuit, literals, replacement):
    """Copy `circuit`, replacing each gate g in `replacement`: (kind, w) with kind 'c0' / 'c1' (a constant), 'w' / 'nw'
    (an existing wire w that does not depend on g, or its negation) or 'a' / 'na' / 'b' / 'nb' (one of g's own inputs,
    possibly negated); consumers of g are connected to the replacement. The copy is built from the outputs in
    dependency order, inputs first; NOTs are then absorbed. Returns (new circuit, new output literals, live gates)."""
    new = rc.Circuit()
    image = {rc.ZERO: (rc.ZERO, 0), rc.ONE: (rc.ONE, 0)}
    for number, node in enumerate(circuit.nodes):
        if node[0] == 'in':
            image[number] = (new.input(), 0)

    def wire_of(wire, negated):
        if not negated:
            return wire
        return new.NOT(wire) if wire >= 0 else (rc.ONE if wire == rc.ZERO else rc.ZERO)

    def target(number):
        node = circuit.nodes[number]
        if number in replacement:
            kind, wire = replacement[number]
            if kind in ('c0', 'c1'):
                return None, kind == 'c1'
            if kind in ('a', 'na', 'b', 'nb'):
                return node[2] if kind in ('a', 'na') else node[3], kind in ('na', 'nb')
            return wire, kind == 'nw'
        return None, None

    stack = [w for w, n in literals]
    while stack:
        number = stack[-1]
        if number in image:
            stack.pop()
            continue
        node = circuit.nodes[number]
        source, negated = target(number)
        if number in replacement and source is None:
            image[number] = (rc.ONE if negated else rc.ZERO, 0)
            stack.pop()
        elif source is not None:
            if source not in image:
                stack.append(source)
                continue
            wire, n = image[source]
            image[number] = (wire, n ^ negated)
            stack.pop()
        elif node[0] == 'not':
            if node[1] not in image:
                stack.append(node[1])
                continue
            wire, n = image[node[1]]
            image[number] = (wire, 1 - n)
            stack.pop()
        else:
            missing = [x for x in node[2:] if x not in image]
            if missing:
                stack.extend(missing)
                continue
            (a, na), (b, nb) = image[node[2]], image[node[3]]
            image[number] = (new.gate(node[1], wire_of(a, na), wire_of(b, nb)), 0)
            stack.pop()
    outputs = [(image[w][0], image[w][1] ^ n) for w, n in literals]
    return absorb_nots(new, [wire_of(w, n) for w, n in outputs], negated_outputs_free=True)


def build_flags(groups, rewrites=True):
    """The finalized group-role flag circuit on width(C(groups, 3)) rank bits (section 4.3, steps 1 to 3), with the
    rewrite stages FLAG_REWRITES[groups] applied (each stage's gate ids refer to the circuit the previous stage
    produced; an entry is (gate, kind) or (gate, kind, wire), see rewrite_gates)."""
    capacity = comb(groups, 3)
    rank_bits = width(capacity)
    raw = rc.Circuit()
    flags = grouped_flags(raw, inputs(raw, rank_bits), groups, capacity)
    wires = [wire for row in flags for role, wire in row]
    assert len(wires) == len(set(wires)) and min(wires) >= 0 and all(flags)
    clean, images, size = finalize_rank_circuit(rc, raw, wires, capacity, rank_bits, negated_outputs_free=True)
    if rewrites:
        for stage in FLAG_REWRITES.get(groups, ()):
            clean, images, size = rewrite_gates(clean, images, {g: (kind, w[0] if w else None) for g, kind, *w in stage})
    return flags, clean, images, size


def verify_rewrites(groups, chunk_bits=20):
    """Exhaustive check, on EVERY rank in [0, C(groups, 3)), that the rewritten flag circuit has the same outputs as
    the unrewritten one (minutes to hours at the listed h; not part of small_case_test)."""
    capacity = comb(groups, 3)
    _, before, lits0, _ = build_flags(groups, rewrites=False)
    _, after, lits1, _ = build_flags(groups)
    chunk = 1 << chunk_bits
    pattern = all_slots(chunk_bits)
    for start in range(0, capacity, chunk):
        count = min(chunk, capacity - start)
        full = (1 << count) - 1
        columns = [(pattern[j] & full) if j < chunk_bits else (full if (start >> j) & 1 else 0)
                   for j in range(width(capacity))]
        outs = []
        for circuit, lits in ((before, lits0), (after, lits1)):
            values = evaluate(circuit, dict(zip(circuit.inputs, columns)), [w for w, n in lits], full)
            outs.append([v ^ (full if n else 0) for v, (w, n) in zip(values, lits)])
        assert outs[0] == outs[1], ('rewrite changes an output', groups, start)
    return capacity


class Query:
    """The whole client query circuit at (groups h, letters b): index -> (q1, q2) and the client state E.

    Inputs: the index bits (LSB first; the low 3e bits are the three letters, role 0 lowest, the rest the colex
    rank), then the m - 1 coins Y_1..Y_{m-1}. Outputs: q1 = the coins themselves (no gates), q2 = Y XOR E on
    coordinates 1..m-1, and E (the weight-3 indicator of T(i)), which the client keeps for reconstruction.
    G_Q = the number of gates that feed q2 or E."""

    def __init__(self, h, b):
        e = b.bit_length() - 1
        assert b == 1 << e and e >= 1
        self.h, self.b, self.m = h, b, h * b
        self.n0 = comb(h, 3) * b ** 3
        flags_raw, clean, images, _ = build_flags(h)
        raw = rc.Circuit()
        index = inputs(raw, width(self.n0))
        low_bits, high_bits = index[:3 * e], index[3 * e:]
        image = {rc.ZERO: rc.ZERO, rc.ONE: rc.ONE}
        position = 0
        for number, node in enumerate(clean.nodes):        # copy the finalized flag circuit onto the rank bits
            if node[0] == 'in':
                image[number] = high_bits[position]
                position += 1
            elif node[0] == 'not':
                image[number] = raw.NOT(image[node[1]])
            else:
                image[number] = raw.gate(node[1], image[node[2]], image[node[3]])
        flags = []
        position = 0
        for row in flags_raw:
            literals = []
            for role, _ in row:
                target, negated = images[position]
                position += 1
                literals.append((role, raw.NOT(image[target]) if negated else image[target]))
            flags.append(literals)
        low, high = square_split(b)
        low_width = width(low)
        halves = []
        for role in range(3):
            bits = low_bits[role * e:(role + 1) * e]
            halves.append((decode(raw, bits[:low_width], low), decode(raw, bits[low_width:], high)))
        # selection (in `raw`): per group, the wires whose pairwise ANDs form the group's b direction bits
        plan = []
        for row in flags:
            if len(row) == 1:                              # one possible role: AND the flag into the low half
                role, flag = row[0]
                low_hot, high_hot = halves[role]
                plan.append((list(high_hot), [raw.AND(flag, wire) for wire in low_hot]))
            else:                                          # several roles: OR of flag-selected half decoders
                low_acc, high_acc = [rc.ZERO] * low, [rc.ZERO] * high
                for role, flag in row:
                    low_hot, high_hot = halves[role]
                    for j in range(low):
                        low_acc[j] = raw.OR(low_acc[j], raw.AND(flag, low_hot[j]))
                    for j in range(high):
                        high_acc[j] = raw.OR(high_acc[j], raw.AND(flag, high_hot[j]))
                plan.append((high_acc, low_acc))
        sources = sorted({w for high_wires, low_wires in plan for w in high_wires + low_wires})
        del flags_raw, clean, images, image, flags, halves
        # absorb the NOTs of this (small) part, then build the products and the masking directly in the result:
        # the same gates the absorbed whole circuit has, without holding two copies of it (memory)
        circuit, literals, _ = absorb_nots(raw, sources, negated_outputs_free=True, consume=True)
        del raw
        literal = dict(zip(sources, literals))

        def and_of(x, y):
            (a, na), (b2, nb) = x, y
            if a < 0:
                a, na = (rc.ONE if (a == rc.ZERO) == bool(na) else rc.ZERO), 0
            if b2 < 0:
                b2, nb = (rc.ONE if (b2 == rc.ZERO) == bool(nb) else rc.ZERO), 0
            return circuit.gate(MOVED[0b1000][2 * na + nb], a, b2)

        direction = []
        for high_wires, low_wires in plan:
            for high_wire in high_wires:
                for low_wire in low_wires:
                    direction.append(and_of(literal[high_wire], literal[low_wire]))
        assert len(direction) == self.m
        m = self.m
        coins = inputs(circuit, m - 1)
        self.q2 = [circuit.XOR(coin, wire) for coin, wire in zip(coins, direction[1:])]
        self.state = direction
        self.circuit = circuit
        self.index = list(circuit.inputs[:width(self.n0)])
        self.coins = coins
        assert circuit.inputs[width(self.n0):] == coins
        self.gates = circuit.size(self.q2 + self.state)
        assert not any(node[0] == 'not' for node in circuit.nodes)


@lru_cache(None)
def query_gates(h, b):
    return Query(h, b).gates


# =====================================================================================================================
# 5. The reconstruction circuit (G_R = 3m - 1, closed form; built in full at every listed point)
# =====================================================================================================================

def build_recon(circuit, first, second, state):
    """x_i = XOR_t E_t AND (a1_t XOR a2_t): m XORs, m ANDs and m - 1 XORs."""
    joined = [circuit.XOR(a, b) for a, b in zip(first, second, strict=True)]
    return xor_sum(circuit, [circuit.AND(e, j) for e, j in zip(state, joined, strict=True)])


@lru_cache(None)
def recon_gates(m):
    circuit = rc.Circuit()
    output = build_recon(circuit, inputs(circuit, m), inputs(circuit, m), inputs(circuit, m))
    return circuit.size([output])


# =====================================================================================================================
# 6. The servers (closed forms, proof.md section 4.2)
# =====================================================================================================================

def server(storage, reads, answer, setup, upload, download, block):
    # every read is one whole block (B = R) and every wire of it feeds a gate (U = R * w)
    return dict(S=storage, R=reads, B=reads, U=reads * block, GA=answer, GP=setup, Cq=upload, Ca=download)


def table_side(h, e, c, block=BLOCK):
    """Group-aligned tiles. None if the layout would need a static suffix or a low key bit set covering a chunk."""
    b = 1 << e
    m, row = h * b, (h - 2) * b
    parts = classes(b, c)
    if min(bits for bits, count in parts) < 2:
        return None
    layout = Layout(block)
    tiles = 0
    for first, many in parts:
        for second, more in parts:
            count = comb(h, 2) * many * more
            layout.add(row, first + second, count)
            tiles += count
    storage, reads, used, select = layout.finish()
    if layout.static or layout.low > min(bits for bits, count in parts) - 1:
        return None
    assert used == reads * block
    flags = (h - 1) * c * decoder_cost(layout.low)
    zsum = sum(nonsingle(bits) * count for bits, count in parts)
    answer = select + flags + (tiles * row - m) + (m - 2)
    setup = m * comb(h - 1, 2) * zsum * zsum + comb(h, 2) * b * b * (h - 2) * zsum
    return server(storage, reads, answer, setup, m - 1, m, block)


def sheet_side(h, e, c, block=BLOCK):
    """Group-aligned low and high sheets. None if the layout would need a static suffix or a covering low key."""
    b = 1 << e
    m, square = h * b, b * b
    parts = classes(b, c)
    if min(bits for bits, count in parts) < 2:
        return None
    layout = Layout(block)
    setup = flags = 0
    for k in range(2, h):
        row = comb(k, 2) * square
        for bits, count in parts:
            layout.add(row, bits, 2 * count)
            setup += 2 * count * row * nonsingle(bits)
    storage, reads, used, select = layout.finish()
    if layout.static or layout.low > min(bits for bits, count in parts) - 1:
        return None
    assert used == reads * block
    for g in range(h):
        low = max([low for k in (h - 1 - g, g) for stripe, low, repeat in stripes(comb(k, 2) * square, 1 << 30, block)],
                  default=0)
        flags += c * decoder_cost(low)
    accumulate = 2 * square * (c * comb(h, 3) - comb(h - 1, 2))
    products = square * (3 * comb(h - 2, 2) + 3 * (h - 2))
    contributions = square * (2 * comb(h - 2, 2) + 3 * (h - 2))
    answer = select + flags + accumulate + products + (contributions - m) + (m - 2)
    return server(storage, reads, answer, setup, m - 1, m, block)


def point(h, e, c, mode, block=BLOCK):
    """The native point of proof.md's theorem at (h, e, c, mode): servers in closed form, G_Q and G_R built."""
    assert 6 <= h <= 8194 and e >= 2 and mode in ('table', 'sheet')
    b = 1 << e
    side = (table_side if mode == 'table' else sheet_side)(h, e, c, block)
    assert side is not None, 'parameters violate the layout conditions of the theorem'
    m = h * b
    gr = recon_gates(m)
    assert gr == 3 * m - 1
    return dict(family='grouped-cubic-gradient', variant='group-' + mode, params=dict(groups=h, letters=b, chunks=c),
                source_stated=False, n0=comb(h, 3) * b ** 3, servers=[side, dict(side)],
                GQ=query_gates(h, b), GR=gr, kc='perfect', kp='perfect')


def scores(p, block=BLOCK):
    sides = p['servers']
    return (max(block * s['R'] + s['GA'] for s in sides), max(s['S'] for s in sides),
            max(s['Cq'] + s['Ca'] for s in sides), p['GQ'] + p['GR'], max(s['S'] + s['GP'] for s in sides))


# =====================================================================================================================
# 7. Whole server and preprocessing circuits (built at small parameters by small_case_test)
# =====================================================================================================================

def chunk_lists(h, b, c):
    """Variables of each group cut into chunks of widths classes(b, c), wider chunks first."""
    groups = []
    for g in range(h):
        start, chunks = g * b, []
        for bits, count in classes(b, c):
            for _ in range(count):
                chunks.append(tuple(range(start, start + bits)))
                start += bits
        groups.append(chunks)
    return groups


class Prep:
    """Preprocessing circuit: star and rectangle parities of database bits, memoised."""

    def __init__(self, circuit, coeff):
        self.circuit, self.coeff, self.memo = circuit, coeff, {}

    def x(self, *triple):
        return self.coeff[tuple(sorted(triple))]

    def star(self, pair, subset):        # XOR of x_{pair + (v,)} over v in subset
        if not subset:
            return rc.ZERO
        key = ('s', pair, subset)
        if key not in self.memo:
            last = self.x(*pair, subset[-1])
            self.memo[key] = last if len(subset) == 1 else self.circuit.XOR(self.star(pair, subset[:-1]), last)
        return self.memo[key]

    def rect(self, target, first, second):   # XOR of x_{target, u, v} over u in first, v in second
        if not first or not second:
            return rc.ZERO
        key = ('r', target, first, second)
        if key not in self.memo:
            if len(first) == 1:
                value = self.star((target, first[0]), second)
            else:
                value = self.circuit.XOR(self.rect(target, first[:-1], second), self.star((target, first[-1]), second))
            self.memo[key] = value
        return self.memo[key]


class Reader:
    """One server: its answer circuit, its memory (preprocessing wires, placed at block boundaries) and reads."""

    def __init__(self, block, upload):
        self.circuit = rc.Circuit()
        self.query = inputs(self.circuit, upload)
        self.block = block
        self.memory = []
        self.reads = []                  # (first block, address wires, read wires)

    def table(self, rows, address):
        assert len(self.memory) % self.block == 0
        base = len(self.memory) // self.block
        for row in rows:
            self.memory.extend(row)
        assert len(self.memory) % self.block == 0
        wires = inputs(self.circuit, self.block)
        self.reads.append((base, list(address), wires))
        return wires


def hot_flags(circuit, bits):
    """NOT-free one-hot flags of len(bits) >= 2 key bits: flag[v] = [bits == v] (v LSB first)."""
    row = [circuit.gate(1 << (2 * v0 + v1), bits[0], bits[1]) for v1 in (0, 1) for v0 in (0, 1)]
    for position in range(2, len(bits)):
        row = [circuit.gate(8 if value >> position else 4, row[value % (1 << position)], bits[position])
               for value in range(2 << position)]
    return row


def select(circuit, bits, legs):
    """legs[v] for v = the value of `bits`: one-hot AND/XOR selection with no NOT gate."""
    if len(bits) == 1:
        return circuit.XOR(circuit.gate(0b0010, bits[0], legs[0]), circuit.AND(bits[0], legs[1]))
    return xor_sum(circuit, [circuit.AND(flag, leg) for flag, leg in zip(hot_flags(circuit, bits), legs, strict=True)])


def read_rows(reader, key, rows, length):
    """Stripe a 2^len(key)-row table and read the row selected by `key`, column by column."""
    selected, start = [], 0
    for stripe, low, repeat in stripes(length, len(key), reader.block):
        for _ in range(repeat):
            wires = reader.table([row[start:start + stripe] for row in rows], key[low:])
            legs = [wires[pos:pos + stripe] for pos in range(0, len(wires), stripe)]
            if low:
                selected.extend(select(reader.circuit, key[:low], [leg[col] for leg in legs]) for col in range(stripe))
            else:
                selected.extend(legs[0])
            start += stripe
    assert start == length
    return selected


def table_answer(reader, prep, symbols, h, b, c):
    m = h * b
    groups = chunk_lists(h, b, c)
    answer = [rc.ZERO] * m
    for g1, g2 in combinations(range(h), 2):
        targets = [t for t in range(m) if t // b not in (g1, g2)]
        for first in groups[g1]:
            for second in groups[g2]:
                key = [symbols[v] for v in first + second]
                rows = []
                for label in range(1 << len(key)):
                    bits = rc.bits_of(label, len(key))
                    left = tuple(v for v, on in zip(first, bits) if on)
                    right = tuple(v for v, on in zip(second, bits[len(first):]) if on)
                    rows.append([prep.rect(t, left, right) for t in targets])
                for t, value in zip(targets, read_rows(reader, key, rows, len(targets))):
                    answer[t] = reader.circuit.XOR(answer[t], value)
    return answer


def sheet_answer(reader, prep, symbols, h, b, c):
    m = h * b
    circuit = reader.circuit
    groups = chunk_lists(h, b, c)
    sheets = [{}, {}]                      # Lo, Hi
    for g in range(h):
        for chunk in groups[g]:
            key = [symbols[v] for v in chunk]
            for side, pairs in enumerate((
                    [(a, z) for a, z in combinations(range(m), 2) if g < a // b < z // b],
                    [(a, z) for a, z in combinations(range(m), 2) if a // b < z // b < g])):
                if not pairs:
                    continue
                rows = []
                for label in range(1 << len(key)):
                    subset = tuple(v for v, on in zip(chunk, rc.bits_of(label, len(key))) if on)
                    rows.append([prep.star(pair, subset) for pair in pairs])
                for pair, value in zip(pairs, read_rows(reader, key, rows, len(pairs))):
                    sheets[side][pair] = circuit.XOR(sheets[side].get(pair, rc.ZERO), value)
    answer = [rc.ZERO] * m
    for a, z in combinations(range(m), 2):
        if a // b == z // b:
            continue
        low, high = sheets[0].get((a, z), rc.ZERO), sheets[1].get((a, z), rc.ZERO)
        answer[z] = circuit.XOR(answer[z], circuit.AND(symbols[a], low))
        answer[a] = circuit.XOR(answer[a], circuit.AND(symbols[z], circuit.XOR(low, high)))
    return answer


def terms_of(h, b):
    """Database position i -> its triple of variables (colex group triple, letters with role 0 lowest)."""
    return [tuple(g * b + letter for g, letter in zip(triple, word))
            for triple in sorted(combinations(range(h), 3), key=lambda t: sum(1 << g for g in t), reverse=False)
            for word in _words(b)]


def _words(b):
    # index low bits: letter of role 0 (largest group) lowest; triples are listed (smallest, middle, largest)
    return [(l2, l1, l0) for l2 in range(b) for l1 in range(b) for l0 in range(b)]


class Servers:
    """Whole preprocessing and both servers' answer circuits at (h, e, c, mode, block)."""

    def __init__(self, h, e, c, mode, block):
        b = 1 << e
        m = h * b
        self.h, self.b, self.m, self.mode, self.block = h, b, m, mode, block
        self.n0 = comb(h, 3) * b ** 3
        self.prep = rc.Circuit()
        data = inputs(self.prep, self.n0)
        self.terms = terms_of(h, b)
        coeff = dict(zip(self.terms, data))
        assert len(coeff) == self.n0
        maker = Prep(self.prep, coeff)
        self.readers = []
        for side in range(2):
            reader = Reader(block, m - 1)
            circuit = reader.circuit
            query = list(reader.query)
            parity = (circuit.XNOR if side else circuit.XOR)(xor_sum(circuit, query[:-1]), query[-1])
            symbols = [parity] + query
            build = table_answer if mode == 'table' else sheet_answer
            reader.answer = build(reader, maker, symbols, h, b, c)
            reader.addresses = [w for base, address, wires in reader.reads for w in address]
            self.readers.append(reader)

    def measured(self):
        out = []
        for reader in self.readers:
            used = sum(len(wires) for base, address, wires in reader.reads)
            out.append(dict(S=len(reader.memory), R=len(reader.reads), B=len(reader.reads), U=used,
                            GA=reader.circuit.size(reader.answer + reader.addresses),
                            GP=self.prep.size(reader.memory), Cq=len(reader.query), Ca=len(reader.answer)))
        return out


# ----- bit-sliced evaluation ------------------------------------------------------------------------------------------

def _gate_value(table, a, b, full):
    out = 0
    if table & 1:
        out |= ~a & ~b
    if table & 2:
        out |= ~a & b
    if table & 4:
        out |= a & ~b
    if table & 8:
        out |= a & b
    return out & full


def evaluate(circuit, given, wanted, full):
    """Values (bit-sliced integers over the slots in `full`) of the wires `wanted`, from input values `given`."""
    value = {rc.ZERO: 0, rc.ONE: full}
    value.update(given)
    for number, node in enumerate(circuit.nodes):
        if node[0] == 'g':
            value[number] = _gate_value(node[1], value[node[2]], value[node[3]], full)
        elif node[0] == 'not':
            value[number] = full ^ value[node[1]]
    return [value[w] for w in wanted]


def run_server(reader, query, stored, full):
    """Execute one server on bit-sliced query columns: reads at their computed addresses, then the answer."""
    value = {rc.ZERO: 0, rc.ONE: full}
    value.update(zip(reader.query, query))
    pending = {}
    for base, address, wires in reader.reads:
        for wire in wires:
            pending[wire] = (base, address, wires)
    done = set()
    for number, node in enumerate(reader.circuit.nodes):
        if node[0] == 'in' and number in pending and number not in done:
            base, address, wires = pending[number]
            hits = {}
            for slot_value in range(1 << len(address)):      # slots whose address equals slot_value
                slots = full
                for bit, wire in enumerate(address):
                    slots &= value[wire] if (slot_value >> bit) & 1 else full ^ value[wire]
                if slots:
                    hits[slot_value] = slots
            for offset, wire in enumerate(wires):
                column = 0
                for slot_value, slots in hits.items():
                    if stored[(base + slot_value) * reader.block + offset]:
                        column |= slots
                value[wire] = column
                done.add(wire)
        elif node[0] == 'g':
            value[number] = _gate_value(node[1], value[node[2]], value[node[3]], full)
        elif node[0] == 'not':
            value[number] = full ^ value[node[1]]
    return [value[w] for w in reader.answer]


# =====================================================================================================================
# 8. The listed native points of this package (id, groups h, letter bits e, chunks c, mode)
# =====================================================================================================================

GRID_K = 9
PARAMS = [
    ('sheet-h16-b128-c7', 16, 7, 7, 'sheet'),
    ('sheet-h16-b128-c13', 16, 7, 13, 'sheet'),
    ('sheet-h16-b128-c15', 16, 7, 15, 'sheet'),
    ('sheet-h16-b128-c17', 16, 7, 17, 'sheet'),
    ('sheet-h30-b64-c4', 30, 6, 4, 'sheet'),
    ('sheet-h30-b64-c5', 30, 6, 5, 'sheet'),
    ('sheet-h30-b64-c6', 30, 6, 6, 'sheet'),
    ('sheet-h30-b64-c7', 30, 6, 7, 'sheet'),
    ('sheet-h30-b64-c8', 30, 6, 8, 'sheet'),
    ('sheet-h30-b64-c9', 30, 6, 9, 'sheet'),
    ('sheet-h30-b64-c13', 30, 6, 13, 'sheet'),
    ('sheet-h58-b32-c5', 58, 5, 5, 'sheet'),
]
FLAG_EXHAUSTIVE = (6, 7, 8, 16, 30, 58)      # every listed h; every rank
FLAG_ANALYTIC = ()
BRANCHES = [   # branch labels small_case_test must fire (see proof.md, branch coverage table)
    'flags: swept + listed rewrites',
    'flags: valid-domain sweep + prune',
    'query: letter half-decoder of 2',
    'query: letter half-decoder of >= 4',
    'query: multi-role group',
    'query: single-role group',
    'server sheet: composed scan',
    'server sheet: cut with remainder',
    'server sheet: even cut',
    'server sheet: full stripes',
    'server sheet: stripe low = 0',
    'server sheet: stripe low = 1',
    'server sheet: stripe low = >= 2',
    'server table: composed scan',
    'server table: cut with remainder',
    'server table: even cut',
    'server table: full stripes',
    'server table: stripe low = 0',
    'server table: stripe low = 1',
    'server table: stripe low = >= 2',
]
FLAG_REWRITES = {   # h -> rewrite stages (proof.md section 4.3); verified on every rank by small_case_test
    16: [[(38, 'w', 7)], [(41, 'w', 18)], [(82, 'w', 7)], [(68, 'w', 15)], [(93, 'w', 7)]],
    30: [[(38, 'w', 7)], [(21, 'w', 10)], [(75, 'w', 7)], [(47, 'w', 21)], [(186, 'nw', 63)]],
    58: [[(61, 'w', 13)], [(64, 'w', 26)], [(80, 'w', 31)], [(67, 'w', 29)], [(209, 'w', 223)], [(185, 'w', 58)], [(379, 'w', 102)]],
}


# =====================================================================================================================
# 9. small_case_test() and the JSON entry point
# =====================================================================================================================

def colex_triple(rank, h):
    """Reference unranking: rank = C(g0, 3) + C(g1, 2) + g2 with 0 <= g2 < g1 < g0 < h."""
    g0 = max(g for g in range(2, h) if comb(g, 3) <= rank)
    rank -= comb(g0, 3)
    g1 = max(g for g in range(1, g0) if comb(g, 2) <= rank)
    return g0, g1, rank - comb(g1, 2)


def slots_of(values, bits):
    """Bit-sliced input columns: column j has bit l set iff bit j of values[l] is 1."""
    columns = [0] * bits
    for slot, v in enumerate(values):
        for j in range(bits):
            if (v >> j) & 1:
                columns[j] |= 1 << slot
    return columns


def all_slots(bits):
    """Columns of all 2^bits values of `bits` variables (slot l = value l)."""
    size = 1 << bits
    columns = []
    for j in range(bits):
        pattern, period = ((1 << (1 << j)) - 1) << (1 << j), 2 << j
        while period < size:
            pattern |= pattern << period
            period <<= 1
        columns.append(pattern & ((1 << size) - 1))
    return columns


COVERAGE = {}


def _hit(name):
    COVERAGE[name] = COVERAGE.get(name, 0) + 1


def check_flags(h, ranks, wire_slots=None):
    """Group-role flag circuit at h: exact outputs on `ranks`; no NOT, no constant and no duplicate wire (up to
    negation) on the slots `wire_slots` (default: `ranks`)."""
    flags_raw, clean, images, size = build_flags(h)
    capacity = comb(h, 3)
    if capacity <= SWEEP_LIMIT:
        _hit('flags: valid-domain sweep' + (' + prune' if capacity <= PRUNE_LIMIT else ''))
        if FLAG_REWRITES.get(h):
            _hit('flags: swept + listed rewrites')
    else:
        _hit('flags: analytic (no sweep)')
        if FLAG_REWRITES.get(h):
            _hit('flags: analytic + listed rewrites')
    rank_bits = width(capacity)
    roles = [(g, role) for g, row in enumerate(flags_raw) for role, _ in row]
    full = (1 << len(ranks)) - 1
    given = dict(zip(clean.inputs, slots_of(ranks, rank_bits)))
    reach, stack = set(), [w for w, _ in images]
    while stack:
        u = stack.pop()
        if u >= 0 and u not in reach:
            reach.add(u)
            node = clean.nodes[u]
            stack += [node[2], node[3]] if node[0] == 'g' else [node[1]] if node[0] == 'not' else []
    assert not any(clean.nodes[u][0] == 'not' for u in reach)
    values = evaluate(clean, given, sorted(reach), full)
    value = dict(zip(sorted(reach), values))
    want = {key: 0 for key in roles}
    for slot, r in enumerate(ranks):
        for role, g in enumerate(colex_triple(r, h)):
            want[(g, role)] |= 1 << slot
    for key, (wire, negated) in zip(roles, images):
        assert (full ^ value[wire] if negated else value[wire]) == want[key], ('flag', h, key)
    if wire_slots is not None:
        full = (1 << len(wire_slots)) - 1
        given = dict(zip(clean.inputs, slots_of(wire_slots, rank_bits)))
        value = dict(zip(sorted(reach), evaluate(clean, given, sorted(reach), full)))
    seen = {}
    for u in sorted(reach):
        if clean.nodes[u][0] == 'g':
            v = value[u]
            assert v not in (0, full), ('constant wire', h, u)
            assert v not in seen and (full ^ v) not in seen, ('duplicate wire', h, u)
        seen[value[u]] = u
    return size


def rank_sample(h, count, seed):
    capacity = comb(h, 3)
    ranks = {0, 1, capacity - 2, capacity - 1}
    for g0 in range(2, h):
        base = comb(g0, 3)
        for g1 in {1, g0 // 2, g0 - 1}:
            for g2 in {0, g1 // 2, g1 - 1}:
                if 0 <= g2 < g1 < g0:
                    ranks.update(v for v in (base + comb(g1, 2) + g2 - 1, base + comb(g1, 2) + g2) if 0 <= v < capacity)
    for j in range(width(capacity)):
        ranks.update(v for v in ((1 << j) - 1, 1 << j) if v < capacity)
    rng = random.Random(seed)
    while len(ranks) < count:
        ranks.add(rng.randrange(capacity))
    return sorted(ranks)


def check_query(h, b):
    """Whole query circuit at (h, b), on EVERY index: q2 = Y XOR E(i) and state = E(i) for every coin vector Y.

    Every q2 output is one XOR gate of one coin with a coin-free wire, and no other gate sees a coin (checked
    below), so its value on all 2^(m-1) coin vectors is fixed by the two values of that coin; both are tested."""
    query = Query(h, b)
    assert query.gates == query_gates(h, b)
    circuit, m, n0 = query.circuit, query.m, query.n0
    coin_set = set(query.coins)
    for t, out in enumerate(query.q2, start=1):
        node = circuit.nodes[out]
        assert node[0] == 'g' and node[1] in (6, 9) and query.coins[t - 1] in node[2:], ('mask', t)
    users = [u for u, node in enumerate(circuit.nodes) if node[0] == 'g' and coin_set & set(node[2:])]
    assert sorted(users) == sorted(query.q2)
    rows = build_flags(h)[0]
    if any(len(r) == 1 for r in rows):
        _hit('query: single-role group')
    if any(len(r) > 1 for r in rows):
        _hit('query: multi-role group')
    _hit('query: letter half-decoder of 2') if square_split(b)[0] == 2 else _hit('query: letter half-decoder of >= 4')
    if b>=32:
        # Partition a complete low 3e-bit cube into blocks of at most 65536.
        # The expected columns use literal digit equality, independent of the DAG.
        e=width(b)
        low_bits=min(16,3*e)
        slots=1<<low_bits
        full=(1<<slots)-1
        base=all_slots(low_bits)
        for start in range(0,n0,slots):
            rank=start//(b**3)
            assert rank==(start+slots-1)//(b**3)
            ix=base+[full*((start>>j)&1) for j in range(low_bits,width(n0))]
            want=[0]*m
            for role,g in enumerate(colex_triple(rank,h)):
                for v in range(b):
                    matches=full
                    for bit in range(e):
                        digit=ix[role*e+bit]
                        matches &= digit if v&(1<<bit) else full^digit
                    want[g*b+v]=matches
            for coin_value in (0,full):
                given=dict(zip(query.index,ix))
                given.update((w,coin_value) for w in query.coins)
                out=evaluate(circuit,given,query.q2+query.state,full)
                assert out[m-1:]==want
                assert all(out[t-1]==coin_value^want[t] for t in range(1,m))
        return n0
    full = (1 << n0) - 1
    index_columns = all_slots(width(n0))
    want = [0] * m
    b3 = b ** 3
    for i in range(n0):
        rank, low = divmod(i, b3)
        for role, g in enumerate(colex_triple(rank, h)):
            want[g * b + (low // b ** role) % b] |= 1 << i
    for coin_value in (0, full):
        given = dict(zip(query.index, index_columns))
        given.update((w, coin_value) for w in query.coins)
        out = evaluate(circuit, given, query.q2 + query.state, full)
        q2, state = out[:m - 1], out[m - 1:]
        assert state == want, ('E', h, b)
        assert all(q2[t - 1] == coin_value ^ want[t] for t in range(1, m)), ('q2', h, b)
    return n0


def completed(columns, parity, full):
    p = full if parity else 0
    for column in columns:
        p ^= column
    return [p] + list(columns)


def check_servers(h, e, c, mode, block, end_to_end_seeds=(), every_database=True, every_query_seed=None):
    """Whole preprocessing and answer circuits at (h, e, c, mode, block): their measured S, R, B, U, G_A, G_P, C_q,
    C_a equal the closed forms; the layout has no unread block and no read position constant on every execution;
    each server's answer equals grad F of its completed query on EVERY query and EVERY database (all unit
    databases, the answer being linear in the database for a fixed query); with end_to_end_seeds, the whole
    protocol returns x_i for EVERY index and EVERY coin vector."""
    b = 1 << e
    m = h * b
    side = (table_side if mode == 'table' else sheet_side)(h, e, c, block)
    assert side is not None
    built = Servers(h, e, c, mode, block)
    assert built.measured() == [side, side], ('closed form', (h, e, c, mode, block), built.measured(), side)
    lows = {low for L in ([(h - 2) * b] if mode == 'table' else [comb(k, 2) * b * b for k in range(2, h)])
            for stripe, low, repeat in stripes(L, 1 << 30, block)}
    for low in lows:
        _hit(f'server {mode}: stripe low = ' + (str(low) if low < 2 else '>= 2'))
    full_stripes = any(L >= block for L in ([(h - 2) * b] if mode == 'table' else [comb(k, 2) * b * b for k in range(2, h)]))
    _hit(f'server {mode}: full stripes') if full_stripes else None
    _hit(f'server {mode}: cut with remainder') if b % c else _hit(f'server {mode}: even cut')
    n0 = built.n0
    # stored bits: every block is read by some address; every read position is nonconstant in some readable block
    for reader in built.readers:
        reached = set()
        for base, address, wires in reader.reads:
            assert address and len(set(address)) == len(address)
            blocks = [base + v for v in range(1 << len(address))]
            reached.update(blocks)
            for offset in range(block):
                assert any(reader.memory[blk * block + offset] >= 0 for blk in blocks), ('constant position', base)
        assert reached == set(range(len(reader.memory) // block))
    checked = 0
    if every_database:
        checked += answers_on_unit_databases(built)
    if every_query_seed is not None:
        checked += answers_on_every_query(built, every_query_seed)
    for seed in end_to_end_seeds:
        checked += end_to_end(built, seed)
    return checked


def answers_on_unit_databases(built):
    """Each server's answer equals grad F of its completed query on EVERY query and EVERY unit database."""
    h, b, m, n0 = built.h, built.b, built.m, built.n0
    queries = 1 << (m - 1)
    slots = queries * n0
    full = (1 << slots) - 1
    qcols = [0] * (m - 1)
    base_cols = all_slots(m - 1)
    rep = 0
    for p in range(n0):
        rep |= 1 << (p * queries)
    qcols = [col * rep for col in base_cols]                 # the same query pattern for every database slot block
    unit = [((1 << queries) - 1) << (p * queries) for p in range(n0)]
    data_given = dict(zip(built.prep.inputs, unit))
    for side_number, reader in enumerate(built.readers):
        stored = evaluate(built.prep, data_given, reader.memory, full)
        answer = run_server_columns(reader, qcols, stored, full)
        ycols = completed(qcols, side_number, full)
        grad = [0] * m
        for position, (u, v, w) in enumerate(built.terms):
            mask = unit[position]
            grad[u] ^= mask & ycols[v] & ycols[w]
            grad[v] ^= mask & ycols[u] & ycols[w]
            grad[w] ^= mask & ycols[u] & ycols[v]
        assert answer == grad, ('answer', (h, b, built.mode, built.block), side_number)
    return slots * 2


def answers_on_every_query(built, seed, chunk_bits=15):
    """Each server's answer equals grad F of its completed query on EVERY query, for one seeded database."""
    m, n0 = built.m, built.n0
    rng = random.Random(seed)
    x = [rng.randrange(2) for _ in range(n0)]
    stored = [built.prep.evaluate(x, reader.memory) for reader in built.readers]
    chunk = 1 << chunk_bits
    full = (1 << chunk) - 1
    low_cols = all_slots(chunk_bits)
    for start in range(0, 1 << (m - 1), chunk):
        qcols = low_cols + [full if (start >> j) & 1 else 0 for j in range(chunk_bits, m - 1)]
        for side_number, reader in enumerate(built.readers):
            answer = run_server(reader, qcols, stored[side_number], full)
            ycols = completed(qcols, side_number, full)
            grad = [0] * m
            for position, (u, v, w) in enumerate(built.terms):
                if x[position]:
                    grad[u] ^= ycols[v] & ycols[w]
                    grad[v] ^= ycols[u] & ycols[w]
                    grad[w] ^= ycols[u] & ycols[v]
            assert answer == grad, ('answer', start, side_number)
    return 2 << (m - 1)


def run_server_columns(reader, query, stored_columns, full):
    """run_server with stored bits given as bit-sliced columns (one slot per (query, database))."""
    value = {rc.ZERO: 0, rc.ONE: full}
    value.update(zip(reader.query, query))
    pending = {}
    for base, address, wires in reader.reads:
        for offset, wire in enumerate(wires):
            pending[wire] = (base, address, offset)
    masks = {}
    for number, node in enumerate(reader.circuit.nodes):
        if node[0] == 'in' and number in pending:
            base, address, offset = pending[number]
            key = (base, tuple(address))
            if key not in masks:
                hits = []
                for v in range(1 << len(address)):
                    slots = full
                    for bit, wire in enumerate(address):
                        slots &= value[wire] if (v >> bit) & 1 else full ^ value[wire]
                    hits.append(slots)
                masks[key] = hits
            column = 0
            for v, slots in enumerate(masks[key]):
                column |= slots & stored_columns[(base + v) * reader.block + offset]
            value[number] = column
        elif node[0] == 'g':
            value[number] = _gate_value(node[1], value[node[2]], value[node[3]], full)
        elif node[0] == 'not':
            value[number] = full ^ value[node[1]]
    return [value[w] for w in reader.answer]


def end_to_end(built, seed):
    """Whole protocol on a seeded random database: for EVERY index i and EVERY coin vector Y the client outputs x_i."""
    h, b, m, n0 = built.h, built.b, built.m, built.n0
    rng = random.Random(seed)
    x = [rng.randrange(2) for _ in range(n0)]
    query = Query(h, b)
    recon = rc.Circuit()
    a1, a2, state = inputs(recon, m), inputs(recon, m), inputs(recon, m)
    output = build_recon(recon, a1, a2, state)
    assert recon.size([output]) == 3 * m - 1
    slots = 1 << (m - 1)
    full = (1 << slots) - 1
    coins = all_slots(m - 1)
    stored = [built.prep.evaluate(x, reader.memory) for reader in built.readers]
    first = run_server(built.readers[0], coins, stored[0], full)
    for i in range(n0):
        given = dict(zip(query.index, [full if (i >> j) & 1 else 0 for j in range(len(query.index))]))
        given.update(zip(query.coins, coins))
        out = evaluate(query.circuit, given, query.q2 + query.state, full)
        q2, e_cols = out[:m - 1], out[m - 1:]
        second = run_server(built.readers[1], q2, stored[1], full)
        given = dict(zip(a1, first))
        given.update(zip(a2, second))
        given.update(zip(state, e_cols))
        got = evaluate(recon, given, [output], full)[0]
        assert got == (full if x[i] else 0), ('end to end', i)
    return n0 * slots


def witness_scan(circuit, outputs, given, full, exempt=frozenset(), other_wires=False):
    """Single-gate replacement scan ({0, 1, a, NOT a, b, NOT b}) on the executions given as bit-sliced input columns.

    For every counted gate g and replacement r, look for an execution on which replacing g by r changes an output:
    the replacement changes g exactly on the slots where g differs from r, and there it is a flip of g, whose effect
    on the outputs is computed exactly by propagating the flip. Returns the (gate, replacement) pairs with no such
    execution among the given ones (an empty result proves that no gate is removable on the whole domain)."""
    nodes = circuit.nodes
    outs = {w for w in outputs if w >= 0}
    reach, stack = set(), list(outs)
    while stack:
        u = stack.pop()
        if u >= 0 and u not in reach:
            reach.add(u)
            node = nodes[u]
            stack += [node[2], node[3]] if node[0] == 'g' else [node[1]] if node[0] == 'not' else []
    users = {u: [] for u in reach}
    for u in reach:
        node = nodes[u]
        for x in (node[2:] if node[0] == 'g' else node[1:2] if node[0] == 'not' else ()):
            if x >= 0:
                users[x].append(u)
    value = {rc.ZERO: 0, rc.ONE: full}
    value.update(given)
    for u, node in enumerate(nodes):
        if node[0] == 'g':
            value[u] = _gate_value(node[1], value[node[2]], value[node[3]], full)
        elif node[0] == 'not':
            value[u] = full ^ value[node[1]]
    left = []
    for g in sorted(u for u in reach if nodes[u][0] in ('g', 'not') and u not in exempt):
        node = nodes[g]
        v = value[g]
        a = value[node[2] if node[0] == 'g' else node[1]]
        diffs = {'c0': v, 'c1': full ^ v, 'a': v ^ a, 'na': full ^ v ^ a}
        if node[0] == 'g':
            diffs.update(b=v ^ value[node[3]], nb=full ^ v ^ value[node[3]])
        changed = {g: full ^ v}
        heap, queued = [g], {g}
        seen = full if g in outs else 0
        while heap and not all(d & seen for d in diffs.values() if d):
            u = heappop(heap)
            if u != g:
                nu = nodes[u]
                if nu[0] == 'g':
                    nv = _gate_value(nu[1], changed.get(nu[2], value[nu[2]]), changed.get(nu[3], value[nu[3]]), full)
                else:
                    nv = full ^ changed.get(nu[1], value[nu[1]])
                if nv == value[u]:
                    continue
                changed[u] = nv
                if u in outs:
                    seen |= nv ^ value[u]
            for y in users[u]:
                if y not in queued:
                    queued.add(y)
                    heappush(heap, y)
        left += [(g, r) for r, d in diffs.items() if not d & seen]
        if other_wires:
            # full standard: any existing wire w that does not depend on g, or its negation
            while heap:
                u = heappop(heap)
                if u != g:
                    nu = nodes[u]
                    if nu[0] == 'g':
                        nv = _gate_value(nu[1], changed.get(nu[2], value[nu[2]]), changed.get(nu[3], value[nu[3]]), full)
                    else:
                        nv = full ^ changed.get(nu[1], value[nu[1]])
                    if nv == value[u]:
                        continue
                    changed[u] = nv
                    if u in outs:
                        seen |= nv ^ value[u]
                for y in users[u]:
                    if y not in queued:
                        queued.add(y)
                        heappush(heap, y)
            below, stack = set(), list(users[g])
            while stack:
                x = stack.pop()
                if x not in below:
                    below.add(x)
                    stack += users[x]
            target = v & seen
            for w in reach:
                if w != g and w not in below and w not in exempt_wires(nodes, w, exempt):
                    x = value[w] & seen
                    if x == target or (x ^ seen) == target:
                        left.append((g, ('wire', w)))
                        break
    return left


def exempt_wires(nodes, w, exempt):
    return exempt if w in exempt else ()


def composed_server(built, side):
    """One server's whole computation as one circuit: database bits -> preprocessing -> stored blocks -> reads (each
    read wire = the challenge's mux tree M over the blocks its address can select; exempt as a rule charge) ->
    answer circuit. Returns (circuit, database inputs, query inputs, answer outputs, exempt gate ids)."""
    reader = built.readers[side]
    c = rc.Circuit()
    data = inputs(c, built.n0)
    query = inputs(c, built.m - 1)
    image = {rc.ZERO: rc.ZERO, rc.ONE: rc.ONE}
    image.update(zip(built.prep.inputs, data))
    for u, node in enumerate(built.prep.nodes):
        if node[0] == 'g':
            image[u] = c.gate(node[1], image[node[2]], image[node[3]])
    memory = [image[w] for w in reader.memory]
    sim = {rc.ZERO: rc.ZERO, rc.ONE: rc.ONE}
    sim.update(zip(reader.query, query))
    pending = {w: (base, address, offset) for base, address, wires in reader.reads for offset, w in enumerate(wires)}
    exempt = set()
    for u, node in enumerate(reader.circuit.nodes):
        if node[0] == 'in' and u in pending:
            base, address, offset = pending[u]
            before = len(c.nodes)
            strings = [[memory[(base + v) * reader.block + offset]] for v in range(1 << len(address))]
            sim[u] = rc.build_mux_tree(c, strings, [sim[w] for w in address])[0]
            exempt.update(range(before, len(c.nodes)))
        elif node[0] == 'g':
            sim[u] = c.gate(node[1], sim[node[2]], sim[node[3]])
    return c, data, query, [sim[w] for w in reader.answer], exempt


def scan_servers(h, e, c, mode, block, queries=None, databases=None, seed=5, other_wires=False):
    """Composed preprocessing + answer circuit of both servers, scanned on (query, database) executions: every query
    times the zero database, every unit database and seeded random ones; or `queries` seeded (query, database)
    pairs. Any execution is valid (the completed query has the server's parity by construction)."""
    built = Servers(h, e, c, mode, block)
    m, n0 = built.m, built.n0
    rng = random.Random(seed)
    if queries is None:     # every query x (zero, every unit and seeded random databases)
        dbs = [0] + [1 << p for p in range(n0)] + [rng.getrandbits(n0) for _ in range(8 if databases is None else databases)]
        slots = [(q, x) for x in dbs for q in range(1 << (m - 1))]
    else:                   # seeded random queries, each paired with a seeded random database
        slots = [(rng.getrandbits(m - 1), rng.getrandbits(n0)) for _ in range(queries)]
    full = (1 << len(slots)) - 1
    total = 0
    for side in range(2):
        circuit, data, query, answer, exempt = composed_server(built, side)
        given = dict(zip(query, slots_of([q for q, x in slots], m - 1)))
        given.update(zip(data, slots_of([x for q, x in slots], n0)))
        left = witness_scan(circuit, answer, given, full, exempt, other_wires)
        assert not left, ('removable server/preprocessing gate', (h, e, c, mode, block), side, left[:4])
        total += len(slots)
    _hit(f'server {mode}: composed scan' + (' (other wires too)' if other_wires else ''))
    return total


SCAN_CASES = [   # (part, case, seeded (query, database) pairs or None = every query x zero/unit/random databases,
                 #  other_wires); the full-standard (other_wires) scans are in certificates/, not in the timed runs
    (1, (3, 2, 1, 'sheet', 32), None, False), (1, (3, 2, 1, 'table', 16), 8192, False),
    (1, (3, 2, 2, 'table', 4), 8192, False), (1, (3, 3, 3, 'sheet', 128), 8192, False),
    (1, (3, 3, 3, 'table', 16), 8192, False), (1, (6, 2, 1, 'sheet', 128), 8192, False),
    (1, (6, 2, 1, 'table', 32), 8192, False),
]
FULL_SCAN_CASES = [   # composed full-standard scans, re-checked by certificates/composed_full_scan.py
    ((3, 2, 1, 'sheet', 32), None), ((3, 2, 1, 'table', 16), 8192), ((3, 2, 2, 'table', 4), 8192),
    ((3, 2, 1, 'sheet', 128), 8192), ((3, 3, 3, 'sheet', 128), 8192), ((3, 3, 3, 'table', 16), 8192),
]
SERVER_CASES = [   # (h, e, c, mode, block): every layout branch of section 4.1 in both modes
    (3, 2, 1, 'table', 4), (3, 2, 1, 'table', 8), (3, 2, 1, 'table', 16), (3, 2, 1, 'table', 32), (3, 2, 2, 'table', 8),
    (3, 2, 1, 'sheet', 8), (3, 2, 1, 'sheet', 32), (3, 2, 1, 'sheet', 64), (3, 2, 1, 'sheet', 128), (3, 2, 2, 'sheet', 32),
]
END_TO_END_CASES = [(4, 2, 1, 'table', 16), (4, 2, 1, 'table', 64), (4, 2, 1, 'sheet', 32), (4, 2, 1, 'sheet', 128)]
REMAINDER_CASES = [(3, 3, 3, 'table', 16), (3, 3, 3, 'sheet', 128)]   # chunk widths (3, 3, 2): cut with remainder
QUERY_CASES = [(4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (4, 8), (6, 8), (4, 16), (6, 16), (4, 32), (4, 64), (4, 128)]


def small_case_test(part=None):
    """Exhaustive small-case checks of every circuit the theorem charges for; returns the number of checks.

    part 0: client circuits, servers and the whole protocol (sections 1 to 5 below); part 1: single-gate
    replacement scans of the composed preprocessing + server circuits (section 6); None: both."""
    COVERAGE.clear()
    checked = 0
    if part in (None, 0):
        checked += _client_cases()
        checked += _server_cases()
    for scan_part, case, queries, other in SCAN_CASES:
        if part in (None, scan_part):
            checked += scan_servers(*case, queries=queries, other_wires=other)
    return checked


def _client_cases():
    checked = 0
    # 1. group-role flag circuits: every rank, and wire-level zero-padding on every rank
    for h in FLAG_EXHAUSTIVE:
        ranks = list(range(comb(h, 3)))
        check_flags(h, ranks, ranks)
        checked += len(ranks)
    for h in FLAG_ANALYTIC:
        # outputs on boundary and seeded ranks; wire level: every gate is WITNESSED nonconstant and distinct (up to
        # negation) from every other wire on the slots used (all ranks when C(h, 3) <= 400,000), which proves it
        # nonconstant and non-duplicate on the whole valid domain
        ranks = rank_sample(h, 2048, h)
        wires = list(range(comb(h, 3))) if comb(h, 3) <= 400000 else rank_sample(h, 1 << 17, h + 1)
        check_flags(h, ranks, wires)
        checked += len(ranks) + len(wires)
    # 2. whole client query circuits: every index, every coin vector
    for h, b in QUERY_CASES:
        checked += check_query(h, b)
    return checked


def _server_cases():
    checked = 0
    # 0. point() at small parameters: closed-form servers, built G_Q (= the query circuit checked in part 0) and G_R
    for mode in ('table', 'sheet'):
        p = point(6, 2, 1, mode, 8)
        assert p['GQ'] == Query(6, 4).gates and p['GR'] == 3 * 24 - 1
        checked += 1
    # 3. whole preprocessing and server circuits: every query, every database
    for case in SERVER_CASES:
        checked += check_servers(*case)
    # 4. whole protocol: every index and every coin vector (two seeded databases), closed forms as in 3
    for case in END_TO_END_CASES:
        checked += check_servers(*case, end_to_end_seeds=(1,), every_database=False)
    # 5. cut with remainder: every query (streamed in slot chunks), seeded database, closed forms as in 3
    for case in REMAINDER_CASES:
        checked += check_servers(*case, every_database=False, every_query_seed=3)
    return checked


def branch_coverage_report():
    return [dict(branch=name, firings=count) for name, count in sorted(COVERAGE.items())]


def nominations():
    return []


def reconstruction_certificate(h,b):
    """Four honest transcripts for each coordinate, evaluated on the actual recovery DAG."""
    m=h*b
    c=rc.Circuit()
    a=inputs(c,m); d=inputs(c,m); e=inputs(c,m)
    out=build_recon(c,a,d,e)
    left,right,state=([0]*m for _ in range(3))
    for t in range(m):
        u,v,w,z=[(t+i*b)%m for i in range(1,5)]
        for i,(target,record,ones) in enumerate([
            ((t,u,v),(),()),
            ((t,u,v),(t,u,v),(t,z)),
            ((t,u,v),(t,u,v),(u,v)),
            ((u,w,z),(t,u,v),(v,z))]):
            assert len(ones)%2==0
            assert len({j//b for j in target})==3
            bit=1<<(4*t+i)
            for j in target:
                state[j]|=bit
            for j in record:
                partners=set(record)-{j}
                if partners<=set(ones):left[j]|=bit
                if partners<=(set(ones)^set(target)):right[j]|=bit
    full=(1<<(4*m))-1
    vals=evaluate(c,dict(zip(a+d+e,left+right+state)),list(range(len(c.nodes))),full)
    assert len(vals)==6*m-1
    di,pr,fold=vals[3*m:4*m],vals[4*m:5*m],vals[5*m:]
    total=0
    for t in range(m):
        assert di[t]==14<<(4*t)
        assert pr[t]==6<<(4*t)
        total|=pr[t]
        if t:assert fold[t-1]==total
    assert vals[out]==total
    # All gates are distinct and nonconstant on these inputs. The proof
    # restricts the comparison for each first XOR to its observable cases.
    seen=set(vals[:3*m])|{0,full}
    seen|={full^v for v in seen}
    for v in vals[3*m:]:
        assert v not in seen
        seen.update((v,full^v))
    return dict(m=m,h=h,b=b,honest_cases=4*m,gate_signatures=3*m-1)



def native_points():
    return [dict(point(*spec[1:]), id=spec[0]) for spec in PARAMS]


def candidate(p, n):
    """The candidate the board derives at size n (section 5.1 padding or 5.2 copies), exact integers."""
    if p['n0'] >= n:
        return dict(kind='pad', k=1), scores(p)
    k = ceil_div(n, p['n0'])
    s = p['servers'][0]
    S = (k - 1) * BLOCK * ceil_div(s['S'], BLOCK) + s['S']
    W = BLOCK * k * s['R'] + k * s['GA']
    C = s['Cq'] + k * s['Ca']
    sel = min(p['GR'] + 2 * 3 * (k - 1) * s['Ca'], k * p['GR'] + 3 * (k - 1))
    L = p['GQ'] + rc.D(n, p['n0']) + sel
    P = S + k * s['GP']
    return dict(kind='copies', k=k), (W, S, C, L, P)


def _yukon_entrypoint():
    raw = sys.stdin.read().strip()
    request = json.loads(raw) if raw else {'mode': 'size', 'k': GRID_K}
    mode = request.get('mode')
    k = int(request.get('k', GRID_K))
    if mode == 'small_case_test':
        start = time.time()
        part = request.get('part')
        checked = small_case_test(part)
        cert = [reconstruction_certificate(h,1<<e) for h,e in sorted({x[1:3] for x in PARAMS})] if part == 0 else []
        rows = branch_coverage_report()
        expected = {b for b in BRANCHES if part is None or (part == 0) == ('composed scan' not in b)}
        if part in (1, 2):
            expected = {b for b in expected if any(b.startswith(f'server {case[3]}: composed scan')
                                                   and b.endswith('(other wires too)') == other
                                                   for p, case, q, other in SCAN_CASES if p == part)}
        print(json.dumps({'mode': 'small_case_test', 'part': part, 'passed': True, 'checked': checked,
                          'native_reconstruction': cert, 'branches_covered': {r['branch'] for r in rows if r['firings'] > 0} == expected,
                          'branch_coverage': rows, 'seconds': round(time.time() - start, 1)}))
    elif mode == 'verify_rewrites':
        start = time.time()
        done = {h: verify_rewrites(h) for h in sorted(FLAG_REWRITES)}
        print(json.dumps({'mode': 'verify_rewrites', 'passed': True, 'ranks': done, 'seconds': round(time.time() - start, 1)}))
    elif mode == 'size':
        assert k == GRID_K, 'this package lists points for n = 10^%d' % GRID_K
        n = 10 ** k
        assert request.get('part', 0) == 0, 'size has one part (0)'
        part = request.get('part')
        out = []
        for p in native_points():
            s1, s2 = p['servers']
            conversion, costs = candidate(p, n)
            out.append({
                'id': p['id'], 'variant': p['variant'], 'params': p['params'],
                'n0': str(p['n0']),
                's1': [str(s1[f]) for f in ('S', 'R', 'B', 'U', 'GA', 'GP', 'Cq', 'Ca')],
                's2': [str(s2[f]) for f in ('S', 'R', 'B', 'U', 'GA', 'GP', 'Cq', 'Ca')],
                'gq': str(p['GQ']), 'gr': str(p['GR']), 'kc': 'p', 'kp': 'p',
                'native': {ax: str(v) for ax, v in zip('WSCLP', scores(p))},
                'candidate': dict(conversion, **{ax: str(v) for ax, v in zip('WSCLP', costs)}),
            })
        print(json.dumps({'mode': 'size', 'k': k, 'part': part, 'count': len(out), 'pts': out}))
    else:
        raise ValueError(f'unknown mode: {mode}')


if __name__ == '__main__':
    _yukon_entrypoint()
