# Triple cubes: two-server PIR from a k-partite triple system (generalised CGKS cube), `C = 4,096`, `L = 13,853` at `n = 10^9`

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the circuits described.
> `costs.py` evaluates the cost theorem (§5), builds every circuit with the procedures of §4, and checks counts,
> exact functions (as polynomials or canonical BDDs) and the no-padding certificates on small cases and at the
> listed points (§4.6). Two native points are listed at `10^9`. The scored headline is `(k, β, T) = (16, 7, 477)`,
> with `n0 = 477·2^21 = 1,000,341,504 ≥ 10^9`, which the board serves at `n = 10^9` by padding (rules §5.1). The
> second listed point `(9, 8, 60)` has `C = 4,608` and `L = 12,465`.

Notation. `w = 32768 = 2^15`. `bitlen(M)` is the number of binary digits of `M ≥ 1`. `[a, b)` is an integer
interval and `⊕` is XOR. `C(k, 3) = k(k − 1)(k − 2)/6`. A *literal* is a wire or its negation. Negations of
internal wires are absorbed into the 4-bit truth table of the consuming two-input gate, so **no circuit below
contains a standalone NOT gate**.

## 0. The theorem

**Parameters.** Integers `k ≥ 3`, `β ≥ 1` and `T` with `C(k − 1, 3) < T ≤ C(k, 3)`, and `β ≥ 2` or `T ≥ 4`. Put

    s = 2^β,   m = k·s,   n0 = T·s³,   N = ⌈n0 / w⌉,   ℓ = bitlen(n0 − 1),
    Π = {(c_t, b_t) : t < T}   (the distinct (role-1, role-2) group pairs of the blocks, §1).

**Theorem.** For every such `(k, β, T)` there is a two-server PIR scheme for databases of `n0` bits, with
**perfect correctness** and **perfect privacy** (`ε_c = ε_p = 0`). For each server `j ∈ {1, 2}` (the two servers
are identical) its circuits have

| Quantity | Value |
|---|---|
| `S_j` | `n0` |
| `R_j` | `N` |
| `B_j` | `N` |
| `U_j` | `n0` |
| `G_A,j` | `T·(4s³ + 3s² − 3s) + |Π|·s² + (3T − k)·s` |
| `G_P,j` | `0` |
| `C_q,j`, `C_a,j` | `m`, `m` |

and, for the client, `G_Q = Γ_Q(k, β, T)` and `G_R = 3m − 1`. `Γ_Q` is the gate count of the deterministic circuit
`QUERY` (§4.2 and §4.3). `costs.py` computes it exactly by building the circuit (`client_counts`), and §4 accounts for
every gate. The client state passed from `Query` to `Reconstruct` is the `m`-bit vector `E(i) = 1_{supp(i)}`.
Rules §2 item 2 says Query outputs "client state and one query `q_j` for each server", and item 4 says "From its
state and `(a_1, a_2)`, the client outputs a bit". §4 charges the state only through the gates of `QUERY` that
compute it (counted in `G_Q`), and its length enters no cost. Hence

    W = w·N + G_A,   S = n0,   C = 2m,   L = Γ_Q + 3m − 1,   P = n0.

**Range.** Every integer triple with `k ≥ 3`, `β ≥ 1`, `C(k − 1, 3) < T ≤ C(k, 3)`, and `β ≥ 2` or `T ≥ 4`. The
lower bound on `T` makes every one of the `k` groups occur in a block. The last condition excludes the three triples
`(3, 1, 1)`, `(4, 1, 2)` and `(4, 1, 3)`. There a group of two coordinates lies in every block, and its state bit
`E_{(g,0)} = ¬i_p` would be a negated input wire, which needs a NOT gate (`costs.py` asserts that every output
literal of `QUERY` is positive, and that `q_2` and `E` are gates, at every tested layout). For `n0 < w` the single block is partly beyond `S_j`, as in the cube scheme.

**Scored instance `(k, β, T) = (16, 7, 477)`.** Here `s = 128`, `m = 2048`, `n0 = 477·2^21 = 1,000,341,504`,
`N = 30,528`, `ℓ = 30` and `|Π| = 98`. The blocks are all `C(15, 3) = 455` triples of `[0, 15)`, then the 21 triples
`(15, b, a)` with `b ≤ 6`, then `(15, 7, 0)` (block `t = 476`; `455 + 21 + 1 = 477`). The pairs `Π` are `(c, b)` with `1 ≤ b < c ≤ 14`
(91 pairs) and `(15, b)` for `b = 1, …, 7`.

| | `S` | `R = B` | `U` | `G_A` | `G_P` | `C_q` | `C_a` | `G_Q` | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| each server | 1,000,341,504 | 30,528 | 1,000,341,504 | 4,026,415,104 | 0 | 2,048 | 2,048 | | |
| client | | | | | | | | 7,710 | 6,143 |

    W = 5,026,756,608    S = 1,000,341,504    C = 4,096    L = 13,853    P = 1,000,341,504.

The server count is `G_A = 477·(4·2^21 + 3·2^14 − 3·2^7) + 98·2^14 + (1431 − 16)·2^7 = 4,024,628,352 + 1,605,632 +
181,120`. The query count is `G_Q = 3,047 + 2,615 + 2,048`:
- 3,047 gates of the index decoder (§4.2), of which `F(476) = 547` are cell-decoder gates;
- 2,615 gates of the sixteen enabled decoders (§4.3);
- 2,048 XORs.

The reconstruction count is `G_R = 3·2048 − 1 = 6,143` (§4.5).

**Second listed point `(9, 8, 60)`.** Here `s = 256`, `m = 2304`, `n0 = 60·2^24 = 1,006,632,960`, `N = 30,720` and
`|Π| = 24`, with `G_A = 4,039,898,880`, `G_Q = 5,554` (530 decoder, 2,720 enabled decoders, 2,304 XORs) and
`G_R = 6,911`. Its costs are `W = 5,046,531,840`, `S = P = 1,006,632,960`, `C = 4,608` and `L = 12,465`.

For comparison, the plain CGKS cube with storage `n` at `n = 10^9` has `C = 6,004` and `L = 15,621` (my submission
`29899e85`).

## 1. The scheme

**Groups, coordinates, blocks.** The `m` query coordinates are split into `k` groups of `s` coordinates each.
Coordinate `(g, o)` (group `g ∈ [0, k)`, offset `o ∈ [0, s)`) is wire `j = g·s + o`. The blocks `t = 0, …, T − 1`
are the first `T` triples `{a < b < c} ⊆ [0, k)` in colex order: ordered by `c`, then `b`, then `a`, so that
`(c, b, a) = (2, 1, 0), (3, 1, 0), (3, 2, 0), (3, 2, 1), (4, 1, 0), …`. Write `(c_t, b_t, a_t)` for block `t`. The
groups `c_t`, `b_t`, `a_t` are the *roles* 1, 2, 3 of block `t`. Because `T > C(k − 1, 3)`, the block
`(k − 1, 1, 0)` occurs, and every group occurs in some block.

**Index.** `i ∈ [0, n0)` arrives on `ℓ` wires. Since `n0 − 1 = (T − 1)s³ + (s³ − 1)`, we have
`ℓ = 3β + bitlen(T − 1)` when `T ≥ 2`, and `ℓ = 3β` when `T = 1`. The *offset fields* are wiring:
- `o_3 = i mod s` (wires `[0, β)`);
- `o_2 = ⌊i/s⌋ mod s` (wires `[β, 2β)`);
- `o_1 = ⌊i/s²⌋ mod s` (wires `[2β, 3β)`);
- the *block field* `t = ⌊i/s³⌋ ∈ [0, T)` (wires `[3β, ℓ)`).

The support of `i` is the 3-set of coordinates

    supp(i) = {(c_t, o_1), (b_t, o_2), (a_t, o_3)}.

Distinct indices have distinct supports. In a block the three groups are distinct, so the support determines the
three coordinates and hence the block's triple. Distinct blocks are distinct triples, and within a block the
offsets are read off the support.

**Layout (both servers).** `DS_j = x`: bit `i` is stored at position `i`, so `S_j = n0`. Block `t` occupies
positions `[t s³, (t + 1) s³)`.

**Preprocessing.** Store `x`; no gates.

**Query.** The client draws `m` fair coins `z ∈ {0,1}^m`, sends

    q_1 = z,    q_2 = z ⊕ 1_{supp(i)},

and keeps the client state `E = E(i) = 1_{supp(i)} ∈ {0,1}^m`.

**Answer (server `j`, query `q = q_j`).** The server reads all `N` blocks and outputs `A(q) ∈ {0,1}^m` with

    A_u(q) = ⊕_{i' : u ∈ supp(i')} x_{i'} · ∏_{v ∈ supp(i') ∖ {u}} q_v.

So `A_u` is the formal partial derivative at `q` of the cubic `F(Y) = ⊕_{i'} x_{i'} ∏_{v ∈ supp(i')} Y_v`. It is
computed by the circuit of §4.4.

**Reconstruction.** From the state `E` and the answers, the client outputs `⊕_u E_u ∧ (A_u(q_1) ⊕ A_u(q_2)) =
⊕_{u ∈ supp(i)} (A_u(q_1) ⊕ A_u(q_2))` (circuit of §4.5).

## 2. Correctness

**Lemma A.** Let `S` be a 3-set of coordinates and `z, z' ∈ {0,1}^m`, with `d = z ⊕ z'`. Then

    ⊕_{u ∈ S} d_u · (∏_{v ∈ S∖u} z_v ⊕ ∏_{v ∈ S∖u} z'_v) = ∏_{u ∈ S} d_u.

*Proof.* Write `S = {1, 2, 3}`. Expand the left side as
`⊕_u (z_u ⊕ z'_u)(z_v z_w ⊕ z'_v z'_w)` over the three choices of `u` (with `{v, w} = S ∖ u`).
- The term `z_1 z_2 z_3` occurs three times (once for each `u`), so once mod 2; the same holds for `z'_1 z'_2 z'_3`.
- Every mixed product, for example `z_1 z'_2 z'_3`, occurs exactly once: it arises only for `u = 1`, from
  `z_1 · z'_2 z'_3`.

So the left side is the sum of all 8 products of one factor from each `(z_u ⊕ z'_u)`, which is
`∏ (z_u ⊕ z'_u) = ∏ d_u`. ∎

**Theorem (correctness).** For every database, every valid `i` and every coin vector,
`⊕_{u ∈ supp(i)} (A_u(q_1) ⊕ A_u(q_2)) = x_i`.

*Proof.* Put `E = supp(i)`. Then `d = q_1 ⊕ q_2 = 1_E`, so `d_u = [u ∈ E]`. By definition,

    ⊕_{u ∈ E} (A_u(q_1) ⊕ A_u(q_2)) = ⊕_{i'} x_{i'} ⊕_{u ∈ E ∩ supp(i')} (∏_{supp(i')∖u} q_1 ⊕ ∏_{supp(i')∖u} q_2).

Because `d_u = 0` for `u ∉ E`, the inner sum may run over all `u ∈ supp(i')` with the factor `d_u`. By Lemma A with
`S = supp(i')`, it equals `∏_{u ∈ supp(i')} d_u = [supp(i') ⊆ E]`. Both are 3-sets, so this is
`[supp(i') = E] = [i' = i]`, since supports are distinct. ∎

The CGKS cube is the special case `k = 3`, `T = 1`. Then the support is one coordinate per axis, and `A` is the
cube scheme's triple of marginals without the server's own bit.

## 3. Privacy

The servers use no coins and never see the client state. Server `j`'s view is `x` (independent of `i`) and `q_j`, of which its reads and answer are
deterministic functions. `q_1 = z` is uniform on `{0,1}^m`. For every fixed `i`, the map `z ↦ z ⊕ 1_{supp(i)}` is a
bijection, so `q_2` is uniform too. Each server's view therefore has the same distribution for every two indices:
`ε_p = 0`.

## 4. Circuits and exact counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free. The circuits
below are built by `costs.py` with a gate builder that absorbs negations into truth tables, never builds a gate
with a constant or repeated input or a degenerate table, and **merges identical gates** (same table, same inputs).
A circuit is the resulting DAG. Its gate count is the number of gates reachable from its outputs; there are no dead
gates.

### 4.1 The range decoder `RDEC(M)` and `F(M)`

For `M ≥ 1` with `k = bitlen(M)`, `RDEC(M)` takes `k` wires holding `t ∈ [0, M]` (LSB first, `t_0, …, t_{k−1}`)
and outputs literals `d_v = [t = v]` for `v = 0, …, M`. (Outside `[0, M]` its outputs are unspecified.)

- `M = 1`: `d_0 = ¬t_0`, `d_1 = t_0` (literals, 0 gates).
- `M = 2` (`t ∈ {0, 1, 2}`, so `t_0 ∧ t_1 = 0` on every valid input): `d_0 = ¬t_0 ∧ ¬t_1` (1 gate),
  `d_1 = t_0`, `d_2 = t_1`. 1 gate.
- `M ≥ 3` (`k ≥ 2`): let `κ = ⌊k/2⌋ ≥ 1`, `H_t = ⌊M / 2^κ⌋` (so `bitlen(H_t) = k − κ`, `H_t ≥ 1`) and
  `R = M mod 2^κ`. Build the *low* decoder `RDEC(2^κ − 1)` on `t_0, …, t_{κ−1}` (outputs `B_l = [lo = l]`,
  `l ∈ [0, 2^κ − 1]`, where `lo = t mod 2^κ`) and the *high* decoder `RDEC(H_t)` on `t_κ, …, t_{k−1}` (outputs
  `A_H = [hi = H]`, `H ∈ [0, H_t]`, where `hi = ⌊t / 2^κ⌋`). Both are used on their valid ranges: `lo` takes every
  value in `[0, 2^κ − 1]` (already for `hi = 0`, because `2^κ − 1 < M`), and `hi` takes every value in `[0, H_t]`.
  For `v = H·2^κ + l ≤ M`: if `H = H_t` and `R = 0` then `v = M` and `d_M = A_{H_t}` (no gate: the only valid
  `t` with `hi = H_t` is `M`); otherwise `d_v = A_H ∧ B_l`, one AND (negated literals absorbed).

*Count.* The two sub-decoders act on disjoint wires, and the `M + 1 − [R = 0]` top-level ANDs have pairwise
distinct input pairs, so `RDEC(M)` has exactly `F(2^κ − 1) + F(H_t) + M + 1 − [R = 0] = F(M)` gates, by induction
(`F(1) = 0`, `F(2) = 1` are the base cases above). Small values: `F(1..20) = 0, 1, 4, 5, 7, 10, 12, 13, 15, 16,
17, 20, 22, 23, 24, 25, 27, 28, 29, 31`; `F(3) = 4` is the full 2-bit decoder, `F(4) = 5` is
`{¬t_1¬t_2 (1 gate); d_0 = ¬t_0·¬t_1¬t_2, d_1 = t_0·¬t_1¬t_2, d_2 = ¬t_0·t_1, d_3 = t_0·t_1, d_4 = t_2}`.

*Correctness.* By induction: `A_H ∧ B_l = [hi = H ∧ lo = l] = [t = v]`; and when `R = 0`, the valid `t` with
`hi = H_t` are `t ∈ [H_t·2^κ, M] = {M}`, so `A_{H_t} = [t = M]`. For `M = 2` the valid inputs are `0, 1, 2`, so
`t_0 = [t = 1]`, `t_1 = [t = 2]` and `¬t_0 ∧ ¬t_1 = [t = 0]`.

**Lemma 2 (no removable decoder gate).** For every `M ≥ 1`, replacing any single gate of `RDEC(M)` by a constant,
by either of its input wires or by the negation of either input wire changes some output `d_v` on some valid
`t ∈ [0, M]`.

*Proof.* By induction on `M`. `M = 1`: no gates. `M = 2`: the gate is `[t = 0]` on `{0, 1, 2}`; constants
differ at `t = 0` or `t = 1`; `t_0` and `¬t_0` differ at `t = 0` resp. `t = 2`; `t_1`, `¬t_1` differ at `t = 0`
resp. `t = 1`. The gate is the output `d_0`. `M ≥ 3`:
- *Top-level AND `d_v = A_H ∧ B_l`.* It is `[t = v]`, which is 1 at exactly one valid `t` (namely `v`), so it
  differs from 0 (at `t = v`) and from 1 (at `t ≠ v`); from `¬A_H` and `¬B_l` at `t = v`. It differs from
  `A_H` unless every valid `t` with `hi = H` has `lo = l`: for `H < H_t` all `2^κ ≥ 2` values of `lo` occur; for
  `H = H_t` the occurring values are `[0, R]`, a single value only if `R = 0`, the case in which no gate is built.
  It differs from `B_l` unless every valid `t` with `lo = l` has `hi = H`: the occurring `hi` values are
  `[0, H_t − 1]` plus `H_t` if `l ≤ R`; this is a single value only if `H_t = 1` and `l > R`. `H_t = 1` means
  `k − κ = 1`, i.e. `k = 2`, i.e. `M = 3` (`M = 2` is a base case), and then `R = 1 = 2^κ − 1 ≥ l`. So the
  exception never occurs. The gate is itself an output.
- *Gate inside the high decoder.* By the induction hypothesis (applied to `RDEC(H_t)`, `H_t < M`, on its valid
  range), the replacement changes some `A_H` at some `hi = H' ∈ [0, H_t]`. The replacement is a function of the
  high wires only, so take `t = H'·2^κ` (valid, `lo = 0`, `B_0 = 1`): the output `d_{H·2^κ}` (an AND
  `A_H ∧ B_0`, or `A_{H_t}` itself when `H = H_t`, `R = 0`) changes.
- *Gate inside the low decoder.* By induction the replacement changes some `B_l` at some `lo = l'`; take
  `t = l'` (valid, `hi = 0`, `A_0 = 1`; `H_t ≥ 1` so the row `H = 0` is complete): `d_l = A_0 ∧ B_l` changes. ∎

**Lemma 2b (no decoder wire equals another existing wire).** In `RDEC(M)` let `T_g ⊆ [0, M]` be the set of
valid inputs on which wire `g` (an input literal `t_j`/`¬t_j` or a gate) is 1. Then (i) no `T_g` is `∅` or
`[0, M]`; (ii) `g ↦ T_g` is injective; (iii) no `T_g` of a gate is the complement of `T_{g'}` of another wire.
Hence no gate equals a constant, another existing wire, or the negation of another existing wire, on every
valid input.

*Proof.* By induction on `M`. `M = 1`: no gates. `M = 2`: the sets are `t_0 ↦ {1}`, `¬t_0 ↦ {0, 2}`,
`t_1 ↦ {2}`, `¬t_1 ↦ {0, 1}` and the gate `↦ {0}`, whose complement `{1, 2}` is none of them. `M ≥ 3`: call a set
*low-field* if it is `T = {t : lo(t) ∈ X}` and *high-field* if `T = {t : hi(t) ∈ Y}`. Every wire of the low
decoder (and every literal `t_j`, `¬t_j`, `j < κ`) is low-field with `X` its set in the sub-decoder; every wire of
the high decoder (and every literal with `j ≥ κ`) is high-field. Two facts: every value of `lo` occurs with
`hi = 0`, and every value `H ∈ [0, H_t]` of `hi` occurs with `lo = 0`, so `X = {lo(t) : t ∈ T, t < 2^κ}` and
`Y = {hi(t) : t ∈ T, lo(t) = 0}` are determined by `T`. Moreover each class `{t : lo(t) = l}` and each class
`{t : hi(t) = H}` with `T`-relevant `H` has at least two elements, except the class `{t : hi(t) = H_t} = {M}`
when `R = 0` (for `{t : lo = l}`: `l` and `2^κ + l` are valid whenever `H_t ≥ 2`, and `H_t = 1` forces `M = 3`,
`R = 1`; for `{t : hi = H}`: `2^κ ≥ 2` values when `H < H_t`, `R + 1` values when `H = H_t`).
- *(i)* Sub-decoder wires are non-constant by induction (and `X`, resp. `Y`, is a proper non-empty subset), so
  `T` is a proper non-empty subset; a top-level gate has `T = {v}`, and `M ≥ 3`.
- *(ii)* Within the low (high) decoder, `T` determines `X` (`Y`), which is injective by induction. A low-field
  `T_X` equal to a high-field `T_Y`: pick `l ∈ X`; then `l ∈ T_Y`, so `0 ∈ Y`, so `T_Y ⊇ [0, 2^κ − 1]`, so `X` is
  everything, contradicting (i). A top-level gate `{v}` is not low-field (classes `lo = l` have ≥ 2 elements) and
  not high-field unless it is `{M}` with `R = 0`, the case in which `d_M` **is** the high-decoder wire `A_{H_t}`
  and no gate is built. Distinct top-level gates accept distinct singletons.
- *(iii)* The complement of a low-field (high-field) set is low-field (high-field), so a gate in a sub-decoder
  equal to the complement of another wire is excluded by (ii) applied to the complemented sub-decoder set (within
  one sub-decoder: by induction (iii); across the two: as in (ii)). For a top-level gate, `[0, M] \ {v}` is not
  low-field (it would have to exclude the whole class of `lo(v)`, which has another element) and not high-field
  unless the class of `hi(v)` is `{v}`, i.e. `v = M`, `R = 0` (no gate); and it is not a singleton since `M ≥ 3`. ∎

Mechanically, `costs.py` mode `client_test` (§4.6) checks `RDEC(M)` on its own: count `= F(M)` for every
`M < 3000` and every decoder size used at the listed points, function on every valid input for `M ≤ 1100` (this
exercises every branch of the construction, including the top row with `R = 0`), and an exhaustive replacement
scan over all valid inputs, observing all `M + 1` outputs, for `M ≤ 130`.

### 4.2 The index decoder `DEC`

`DEC` maps the index wires to, for every group `g`:
- a literal `b_g = [g ∈ {c_t, b_t, a_t}]` (or the constant 1, when every block contains `g`);
- `β` literals `o_g` holding the offset of `g` in block `t` whenever `b_g = 1`.

*Cells and cell sets.* If `T ≥ 2`, `RDEC(T − 1)` (§4.1) acts on the block field (wires `[3β, ℓ)`, `t ∈ [0, T)`,
every value valid). Its outputs are the *cell* wires `[t = v]`. Every wire that depends only on the block field
(the block-field wires themselves, the decoder's gates, and the OR gates below) is identified with its *cell set*
`Λ(w) = {t : w = 1}`. A negated literal has the complementary cell set. For each group `g` and role `r`, let

    A_g = {t : g is a role of block t},    R_{g,r} = {t : the role-r group of block t is g},

and let `ρ_g` be the number of roles `r` with `R_{g,r} ≠ ∅`. The shift of role `r` is `σ_r = 2β, β, 0` for
`r = 1, 2, 3`.

*The table `K` and the pieces `P`.* `K` maps cell sets to existing literals. It initially holds every gate of the
cell decoder and every block-field wire, each with its complement as the negated literal. The *pieces* `P` are a
list of positive literals: the decoder gates and block-field wires in creation order, followed by the negated
block-field wires (each one only when its cell set is not already that of a piece). Every OR gate built below is appended to `P` and entered in `K` (with its complement).

*`COVER(S)`*, for a non-empty cell set `S`:
- if `S = [0, T)`, the result is the constant 1; this case arises only for `A_g = [0, T)`;
- if `S ∈ K`, the result is that literal (no gate);
- otherwise, cover `S` greedily by disjoint pieces. Let `Rem := S`. While `Rem ≠ ∅`, choose the non-empty piece
  `W ∈ P` with `W ⊆ Rem`, maximising first `|W|`, then minimising the least cell, then taking the earliest piece;
  then `Rem := Rem ∖ W`. A suitable piece always exists, because the single cells are pieces.
- OR the chosen pieces left to right. After each OR, if the partial union is already in `K`, that literal is used
  (no gate); otherwise a new OR gate is built and recorded.

The result's cell set is exactly `S`.

*Construction.* For `g = 0, 1, …, k − 1` in this order:
1. `b_g := COVER(A_g)`.
2. If `ρ_g = 1`, with the one role `r`, then `o_g` is the `β` index wires `[σ_r, σ_r + β)` (wiring).
3. If `ρ_g ≥ 2`:
   - for each role of `g`, in increasing shift order, `c_{g,r} := COVER(R_{g,r})`;
   - bit `p` of `o_g` is the left-to-right OR chain of `c_{g,r} ∧ i_{σ_r + p}` over the roles of `g` in increasing
     shift order. That is `ρ_g` ANDs and `ρ_g − 1` ORs per bit, minus any gate that already exists (merged).

*Function.* Let `i` be valid with block `t`.
- Since `Λ(b_g) = A_g`, `b_g = [g ∈ t]`.
- If `g ∈ t` in role `r`, then `t ∈ R_{g,r} = Λ(c_{g,r})`, and `t ∉ R_{g,r'}` for the other roles `r'` of `g`. So
  `o_g = o_r`, the offset of `g`.
- If `g ∉ t`, every `c_{g,r}` is 0 at `t`, so `o_g = 0` whenever `ρ_g ≥ 2`.

*Count.* The gates of `DEC` are:
- the `F(T − 1)` gates of the cell decoder;
- the OR gates built by `COVER`;
- the AND and OR gates of the offset chains.

`costs.py` builds them exactly as described. At the scored instance `(16, 7, 477)`, `DEC` has 3,047 gates, of which
`F(476) = 547` are cell-decoder gates. There `ρ_g = 1, 2, 3, …, 3, 2, 1, 1` (eleven 3s) for `g = 0..15`. At
`(9, 8, 60)`, `DEC` has 530 gates (`F(59) = 84`), with `ρ_g = 1, 2, 3, 3, 3, 3, 2, 1, 1`.

### 4.3 Query: `G_Q = Γ_Q(k, β, T)`

*Enabled decoder `EDEC_b(v; e)`* (`b ≥ 1` wires `v`, enable `e`). It outputs `e ∧ [v = u]` for `u ∈ [0, 2^b)`.
- If `e` is the constant 1, it is `RDEC(2^b − 1)`.
- For `b = 1`, the outputs are `e ∧ ¬v_0` and `e ∧ v_0`. In the *inside* variant, valid when `v = 0` whenever
  `e = 0`, the second output is `v_0` itself (no gate), since then `e ∧ v_0 = v_0`.
- For `b ≥ 2`, let `κ' = ⌈b/2⌉`. A plain `RDEC(2^{κ'} − 1)` acts on the low `κ'` wires, an `EDEC_{b−κ'}` of the
  same variant acts on the high wires, and output `u` is `hi_{⌊u/2^{κ'}⌋} ∧ lo_{u mod 2^{κ'}}`: `2^b` ANDs.

So `EDEC_b` has `X(b) = 2^b + F(2^{κ'} − 1) + X(b − κ')` gates, with `X(1) = 2` (1 in the inside variant), before
merging. Decoders on the same wires are merged: two groups with `ρ_g = 1` and the same role share their low
decoders.

*Function.* By induction, `hi_H ∧ lo_l = e ∧ [v_hi = H] ∧ [v_lo = l] = e ∧ [v = u]`. In the inside variant, the base
output `v_0` equals `e ∧ v_0` because `v_0 = 0` when `e = 0`.

*Query circuit `QUERY`.* Inputs are the `ℓ` index wires and the `m` coins. Outputs are `q_1`, `q_2` and the client
state `E`.
- Build `DEC` (query version).
- For each group, `E_g = EDEC_β(o_g; b_g)`, in the inside variant iff `ρ_g ≥ 2`. When `ρ_g ≥ 2`, every `c_{g,r} ⊆
  A_g`, so `o_g = 0` whenever `b_g = 0`.
- Output `q_1 = z` (wiring), the state `E = (E_g)_g` (wiring), and `q_2` with `q_{2,(g,o)} = z_{(g,o)} ⊕ E_{g,o}`:
  `m` XOR gates.

By §4.2, `E_{g,o} = [g ∈ t ∧ o = offset of g] = [(g, o) ∈ supp(i)]`, so the state is `1_{supp(i)}` and
`q_2 = z ⊕ 1_{supp(i)}`.

`Γ_Q` is the number of gates of this circuit: 7,710 at the scored instance `(16, 7, 477)` (3,047 in `DEC`, 2,615 in
the sixteen enabled decoders, 2,048 XORs) and 5,554 at `(9, 8, 60)`.

*Exact checks.* `costs.py` checks the query function exactly (§4.6):
- at the 17 small instances, for every valid index, as polynomials in all `m` coins (`test_query_exact`);
- at both listed points, over all `n0` valid indices and all coins, by canonical BDDs (`test_query_bdd`).

It also checks `EDEC` alone: function on every input for `b ≤ 10` in all three variants, and an exhaustive
replacement scan for `b ≤ 6`.

### 4.4 Server: `G_A,j = T(4s³ + 3s² − 3s) + |Π| s² + (3T − k) s`, `R_j = B_j = N`, `U_j = n0`

*Reads.* `N` read nodes at the constant addresses `0, …, N − 1` (empty offsets), each a distinct block:
`R_j = B_j = N`. Position `p` is wire `p mod w` of read node `⌊p / w⌋`. Read wires of positions `≥ n0` are not used.

*Gates.* Each block is a full `s × s × s` cube. In the cube scheme's notation (my submission `29899e85`, §4.3), its
axis `a` is the offset of role 3 (group `a_t`, query bits `s^1 = q_{(a_t, ·)}`), axis `b` is role 2 (`s^2 =
q_{(b_t, ·)}`) and axis `c` is role 1 (`s^3 = q_{(c_t, ·)}`). Its row index is `ρ = o_2 + s·o_1`, so cell
`(a, b, c)` is position `t s³ + a + s·ρ`. For block `t`, every chain being a left-to-right XOR of its terms:
1. Row sums `U_ρ = ⊕_{a} (s^1_a ∧ x_{a,ρ})` for the `s²` rows: `s²(2s − 1)` gates.
2. `P^2[b] = ⊕_{c} (s^3_c ∧ U_{b + s c})`: `s(2s − 1)` gates. This is the block's contribution to the answer at
   `(b_t, b)`.
3. `P^3[c] = ⊕_{b} (s^2_b ∧ U_{b + s c})`: `s(2s − 1)` gates, the contribution at `(c_t, c)`.
4. Row masks `μ_ρ = s^2_b ∧ s^3_c`. These depend only on the pair `(c_t, b_t)`, so blocks with the same pair share
   them (identical gates are merged): `|Π|·s²` gates in total over all blocks.
5. `P^1[a] = ⊕_ρ (μ_ρ ∧ x_{a,ρ})`: `s(2s² − 1)` gates, the contribution at `(a_t, a)`.

Per block, without masks: `(2s³ − s²) + 2(2s² − s) + (2s³ − s) = 4s³ + 3s² − 3s`.

6. *Accumulation.* For each coordinate `(g, o)`, `A_{(g,o)}` is the left-to-right XOR, over the blocks containing
   `g` in block order, of that block's contribution at `(g, o)`. A group in `cnt_g` blocks costs
   `(cnt_g − 1)·s` gates, and `Σ_g cnt_g = 3T`.

The total is `G_A = T(4s³ + 3s² − 3s) + |Π| s² + (3T − k) s`. The outputs are the `m` bits `A_{(g,o)}`, so
`C_a,j = m`. They equal the formula of §1: `s^3_c ∧ U_ρ = ⊕_a s^1_a s^3_c x_{a,ρ}`, and so on, and the
contribution of block `t` at a coordinate of group `g` is the sum over the indices of block `t` whose support
contains that coordinate.

*Used bits.* Every stored position `< n0` feeds the AND `s^1_a ∧ x_{a,ρ}`: `U_j = n0 = S_j`.

*No padding in the answer circuit.* The valid executions of an answer circuit are **all** pairs (query,
database). `q_1 = z` is uniform on `{0,1}^m`, `q_2` is uniform too, and the database is arbitrary. So every wire
computes a multilinear polynomial over GF(2) in the query bits `q` and the stored bits `x`, and two wires are equal
on every valid execution iff their polynomials are equal. Write block `t`'s gates as follows, with
`ρ = b + s·c`, query vectors `s^1, s^2, s^3` for roles 3, 2, 1, and `x_{a,ρ}` its stored bits:
- `α_{a,ρ} = s^1_a ∧ x_{a,ρ}`, and the chain prefixes `U^{(a)}_ρ = U^{(a−1)}_ρ ⊕ α_{a,ρ}` (so `U_ρ = U^{(s−1)}_ρ`);
- `β_{c,b} = s^3_c ∧ U_ρ` with its `P^2[b]` chain, and `γ_{b,c} = s^2_b ∧ U_ρ` with its `P^3[c]` chain;
- `μ_ρ = s^2_b ∧ s^3_c`, then `δ_{a,ρ} = μ_ρ ∧ x_{a,ρ}` with its `P^1[a]` chain;
- the accumulation XORs.

The arguments below take the query and the database freely.

*(1) No gate is a constant, a negated wire or equal to another wire (kind 3).* Every gate's polynomial is non-zero
and has no constant term: AND and XOR of such polynomials keep `f(0) = 0`, and each gate has a monomial that no
cancellation removes. So no gate is constant, and none is the negation of a wire (that would need constant term 1).
Distinct gates have distinct monomial sets:
- `α_{a,ρ} = q_a x_{a,ρ}` is a single monomial;
- a `U` prefix is the sum over `a' ≤ a` (one row);
- `β`, `γ` and `μ` multiply by one query bit of role 1 or 2;
- chain prefixes are sums over distinct index sets;
- terms of different blocks contain different stored bits;
- accumulation prefixes are sums over distinct block sets.

`costs.py` (`test_answer_distinct`) checks this exactly at all 17 small instances. It computes the polynomial of
every gate and of every input, and checks that the polynomials are non-zero, have no constant term and are pairwise
distinct.

*(2) No gate is removable (replacement by `0, 1, a, ¬a, b, ¬b` for its inputs `a, b`).* Each gate is a non-degenerate
function of its two inputs, so each replacement differs from it on some pair `(a, b)` of input values. It is enough
to reach each of the four pairs while the gate stays *observable*, meaning that flipping it flips an output.
- *Observability.* Every path from a gate to an output passes only through XOR gates (chains and accumulation,
  which always propagate a flip) and through ANDs whose other input is a query bit (`β`, `γ`), or `μ` ANDed with a
  stored bit (`δ`). Set those side inputs to 1:
  - `s^3_c = 1` for the `U` row `ρ`;
  - `x_{a,ρ} = 1` for a mask.

  Then every gate of block `t` reaches an output: the `U` row through `β_{c,b}` and `P^2[b]` to
  `A_{(b_t, b)}`; `μ_ρ` through `δ_{a,ρ}` to `A_{(a_t, a)}`; the rest directly.
- *The four input pairs.* These are reached by bits that the observability condition leaves free:
  - `α`: `(s^1_a, x_{a,ρ})`;
  - `U` chain XOR: the previous prefix (the earlier `x_{a',ρ}`) and `α_{a,ρ}`;
  - `β` and `γ`: the query bit and `U_ρ` (via `x`);
  - `P^2`/`P^3`/`P^1` chain XORs: the earlier terms and the new term, which have disjoint stored bits;
  - `μ`: `(s^2_b, s^3_c)`;
  - `δ`: `μ` and `x_{a,ρ}`;
  - accumulation XOR `u ⊕ τ`: the earlier blocks' and this block's stored bits on the same coordinate.

  In each case the two inputs depend on disjoint free bits, so all four pairs occur.

No answer bit is ignored: `A_{(g,o)}` is used when `(g, o) ∈ supp(i)`. Two answer bits are never equal, by (1).

`costs.py` (mode `server_test`) runs the answer circuit with its read nodes at the 17 small instances.
- **Exact function** (`test_answer_exact`): it computes the GF(2) polynomial of every output over all `m` query bits
  and all `n0` stored bits (variables for the read-node bits at positions `< n0`, constant 0 beyond). It checks that
  this polynomial is exactly `A_u` of §1, term for term, so the answer is right for every query and every database.
  It also checks that the read addresses are the constants `0, …, N − 1`.
- **Correctness identity** of §2, as polynomials, for every valid index: `⊕_{u ∈ supp(i)} (A_u(z) ⊕ A_u(z ⊕
  1_{supp(i)})) = x_i` identically in all `z` and `x`. The substitution `q_v ↦ z_v ⊕ 1` is expanded monomial by
  monomial.
- It checks `G_A` and `R_j`.
- It checks (1) above exactly (`test_answer_distinct`).
- As a supplementary check of (2), it runs a single-gate replacement scan over 4,000 random (query, database) pairs
  (every pair when `m + n0 ≤ 16`); a witness is conclusive.
- With `(k, β, T) = (3, 5, 1)` and `(4, 5, 2)` (`n0 = w` and `2w`, so `N = 1` and `N = 2` read nodes), it checks the
  count and the exact polynomial identity of every output.

At the listed points, `test_listed` recomputes `G_A` term by term: rows, `P^2`, `P^3`, masks over `Π`, `P^1` and
accumulation.

### 4.5 Reconstruction: `G_R = 3m − 1`

*Circuit `RECON`.* Inputs are:
- the two answers `A^1 = A(q_1)` and `A^2 = A(q_2)`, `m` bits each;
- the client state `E`, `m` bits.

It has three layers:
1. `y_u = A^1_u ⊕ A^2_u`: `m` XORs.
2. `t_u = E_u ∧ y_u`: `m` ANDs.
3. The output is the XOR of `t_0, …, t_{m−1}` by a balanced tree: `m − 1` XORs. Neighbours are paired level by
   level, and an odd last element moves up a level unchanged.

So `G_R = 3m − 1` exactly; no gate is merged, since all inputs are distinct.

*Function.* The output is `⊕_u E_u (A^1_u ⊕ A^2_u)`. On every valid execution `E = 1_{supp(i)}` (§4.3), so it equals
`⊕_{u ∈ supp(i)} (A_u(q_1) ⊕ A_u(q_2)) = x_i` by §2.

*Exact check.* `costs.py` (`test_recon_exact`) computes the circuit's GF(2) polynomial over **all** `3m` inputs at
every small instance and at both listed points. It checks that the polynomial is exactly
`⊕_u (E_u A^1_u ⊕ E_u A^2_u)` and that the count is `3m − 1`.

*No padding in `RECON`.* The arguments use real executions with the F1 database of §4.6. Take `z = e_u` for a
coordinate `u = (g, o) ∈ supp(i)`, with arbitrary bits on the line `{i' : supp(i') ∖ {u} = supp(i) ∖ {u}}` and zeros
elsewhere. Then `A(q_1) = 0`, and `A(q_2)` is supported on group `g`, where it equals the line's bits. So `y` is
non-zero only on coordinates `(g, o')` of the line. On the support, `y` is non-zero only at `u`, where `y_u = x_i`.
- *Kind 3.*
  - The all-zero database makes every gate 0, so no gate is the constant 1 or the negation of a wire.
  - With `x_i = 1`, every gate whose coordinate set contains `u` is 1: `y_u`, `t_u` and the tree nodes above `t_u`.
    So no gate is the constant 0.
  - Two distinct tree nodes have different coordinate sets. Taking `u` in exactly one of them, with `x_i = 1`, makes
    one node 1 and the other 0.
  - `y_{u'}` with `u' = (g, o') ∉ supp(i)` and the line bit at `u'` set to 1 has `y_{u'} = 1` while `t_{u'} = 0`.
    The same execution separates `y_{u'}` from tree nodes and other `y`, `t`. It separates `y_u` from `A^1_u` too
    (since `A^1 = 0`), and the swapped execution separates `y_u` from `A^2_u`.
- *Removable gates.* By the same executions, each gate takes the input pairs that separate it from
  `0, 1, a, ¬a, b, ¬b`, and every path to the output is XOR-only above the `t` layer:
  - `y_u` sees `(A^1_u, A^2_u) = (0, 0)` and `(0, 1)`, and `(1, 0)` from the swapped execution;
  - `t_u` sees `E_u = 1` with `y_u = 0` and `y_u = 1`, and `E_{u'} = 0` with `y_{u'} = 1`;
  - a tree XOR sees each of its sides 1 alone (and both 1 when both contain support coordinates on F2
    executions).

  `costs.py` confirms every case by the witnessed scans of §4.6.

### 4.6 No-padding certificates and tests (rules §5, §8.5)

**Index-only wires: exact distinctness (BDD certificate).** In `QUERY`, every gate that depends only on the index
wires is assigned its canonical reduced ordered BDD over the `ℓ` index bits, restricted to the valid indices
`i < n0` (conjunction with the BDD of `[i < n0]`). `costs.py` (`distinct_index_wires`) checks three things for every
reachable such gate, on the valid indices:
- it is non-constant;
- it differs from every other such wire and from every index literal;
- it differs from the negations of all of these.

Canonical BDDs are equal iff the functions are equal, so this is an exact proof over all `n0` valid indices. It runs
at every listed point and at every small instance. `RECON` has no index-only wires.

**Wires that depend on coins.** In `QUERY`, the only gate that reads coin `z_u` is `q_{2,u} = z_u ⊕ E_u`. It is not
constant; it differs from `z_u` and `¬z_u` (vary `i`) and from `E_u` and `¬E_u` (vary `z_u`); no other wire depends
on `z_u`.

**Exact functions (all inputs, no sampling).**
- `QUERY` at the small instances (`test_query_exact`): for every valid index, the outputs as polynomials in all `m`
  coins are exactly `q_{1,u} = z_u`, `q_{2,u} = z_u ⊕ [u ∈ supp(i)]` and `E_u = [u ∈ supp(i)]`.
- `QUERY` at both listed points (`test_query_bdd`), over all `n0` valid indices and all coins:
  - `q_{1,u}` is the coin wire;
  - `q_{2,u}` is one gate on `z_u` and an index-only wire, and with `z_u` fixed to 0 and to 1 its BDD on the valid
    indices is `[u ∈ supp(i)]` and its negation;
  - `E_u`'s BDD on the valid indices is `[u ∈ supp(i)]`, built independently as the OR over the roles `r` of `g` of
    `[block field ∈ R_{g,r}] ∧ [offset field r = o]`.
- `RECON`, everywhere (`test_recon_exact`): the exact polynomial over all `3m` inputs (§4.5).
- The answer circuit at the small instances and the two read layouts (`test_answer_exact`): the exact polynomial
  of every output over all query and database bits (§4.4). The correctness identity of §2 is checked as
  polynomials for every index.

Together these check the whole protocol at the small instances for every index, coin vector and database. At the
listed points they check both client circuits exactly. The server circuit at a listed point is built by the same
code as at the small instances, and its count is checked term by term.

**Removable gates: witnessed scans.** For every listed circuit, `costs.py` (`fault_scan`) takes every reachable gate
and each replacement in `{0, 1, a, ¬a, b, ¬b}` (`a`, `b` its inputs). For each, it finds an execution in an explicit
list of **valid** executions on which some output changes; the outputs of `QUERY` include the state `E`. The scan
uses bit-sliced evaluation with event-driven propagation. Every execution in the lists is valid, so a witness proves
that the replacement changes an output, and a sampled scan that witnesses every gate is conclusive.
- *Query executions:*
  - for every coordinate `(g, o)`, an index whose block contains `g` with offset `o` (other offsets and the block
    random);
  - for every block, the offsets `(0, 0, 0)`, `(s − 1, s − 1, s − 1)` and, for each role, that role's offset
    `s − 1` with the others 0;
  - per-block random offsets;
  - random coins.
- *Reconstruction executions* (real protocol executions `(x, i, z)`, with the answers computed from an explicit
  sparse database):
  - F1: `z = e_u` for one coordinate `u` of `supp(i)`, with random database bits on the line through `u`. Run once
    with `x_i = 1` forced, once with `x_i = 0` forced, and once with the two queries swapped, for every coordinate
    `(g, o)`.
  - F2: `z = e_u + e_{u'}`, where `u` and `u'` are two coordinates of the same group, one of them in `supp(i)`.
  - F3: `z = 0` with `x_i = 1`.
  - F4: random `z` with a random sparse database.
  - F5: for blocks `t` and groups `g'` outside them, `z = e_u + e_v`, where `u ∈ supp(i)` and
    `{g', group(u), group(v)}` is a block, with the database dense or random on the line through `g'`. This gives
    `y ≠ 0` off the support.
  - F0: `x = 0`.

Every gate of `QUERY` and of `RECON` is witnessed for all six replacements at both listed points:
- `(16, 7, 477)`: 5,864 query executions and 18,035 reconstruction executions;
- `(9, 8, 60)`: 2,964 and 9,065.

**Small instances.** These are 17 shapes `(k, β, T)`: `(3,2,1)`, `(4,2,2)`, `(4,1,4)`, `(5,1,5)`, `(5,1,7)`,
`(5,1,10)`, `(6,1,11)`, `(6,1,17)`, `(4,2,3)`, `(4,2,4)`, `(5,2,6)`, `(5,2,9)`, `(6,2,12)`, `(7,1,23)`, `(7,1,35)`,
`(3,3,1)` and `(4,3,2)`. They include `T = 1` (no index decoder, every `b_g = 1`), groups in every block, every
`ρ_g ∈ {1, 2, 3}` and offsets of 1 to 3 bits. On them, mode `client_test` checks:
- **functions, exactly:** the query function for every valid index and all coins, and the reconstruction
  polynomial over all inputs. Together with the exact answer polynomials and the §2 identity of mode
  `server_test`, these prove output `= x_i` for every `(x, i, z)`.
- **no padding:**
  - every output literal of `QUERY` is positive, and `q_2`, `E` are gates;
  - the BDD certificate of `QUERY`;
  - supplementary witnessed single-gate replacement scans: of `QUERY` over every valid index with every coin vector
    (when `n0·2^m ≤ 3·10^5`, otherwise 4 random coin vectors per index), and of `RECON` over the real-execution
    families above plus 1,000 random real executions.
- **counts:** `G_Q` and `G_R` against `client_counts`.

No gate of either client circuit is removable at any small instance.

**Scope.** The theorem's counts are exact at every point of its range. Only the listed points are claimed to be
padding-free: both are fully certified by the tests above. Rules §5 allows a theorem's range to contain padded
instances, which then cannot be listed.

**Modes** (initial runs, each well under 120 s and 512 MB on my machine):
- `client_test` (about 37 s, 75 MB): `RDEC` (count `= F(M)` for `M < 3000` and the listed decoder sizes; function
  for `M ≤ 1100`; scan for `M ≤ 130`), `EDEC`, and the small-instance client tests above;
- `server_test` (about 37 s, 250 MB): the answer tests of §4.4 (exact polynomials, distinctness, identity), plus the full listed-point certificate of the
  headline `(16, 7, 477)`: circuits built and counted, BDD certificate, exact query (BDD) and reconstruction
  (polynomial) functions, witnessed scans, and the server count term by term;
- `listed_test` (about 15 s, 110 MB): the same certificate for `(9, 8, 60)`. It prints the listed points at `10^9`
  as checker records, headline first;
- `size` prints the listed points at `10^9`.

`small_case_test()` (the Python function) runs all of the above.

## 5. The cost theorem

Collecting §4, each server has:
- `S_j = n0`, `R_j = B_j = N` and `U_j = n0`;
- `G_A,j = T(4s³ + 3s² − 3s) + |Π| s² + (3T − k) s` and `G_P,j = 0`;
- `C_q,j = C_a,j = m`.

The client has `G_Q = Γ_Q(k, β, T)` (the gate count of the circuit of §4.2 and §4.3) and `G_R = 3m − 1`. Both
servers are identical, so

    W = w N + G_A,   S = n0,   C = 2m,   L = Γ_Q + 3m − 1,   P = n0,

with perfect correctness and privacy, exactly, for every `(k, β, T)` in the range. `costs.py` evaluates exactly
these quantities (`point_of`, `GA_formula`, `client_counts`).

**No padding (rules §5), for the listed points.**
1. Every stored bit is used (§4.4).
2. Every query bit is used. Query bits are independent coins or `z_u ⊕ E_u`, and are never equal to one another on
   every execution. Answer bits are used and pairwise distinct (§4.4).
3. No removable gate or read: §4.1, §4.4 and §4.5, and the certificates of §4.6. The `N` reads are the only access
   to distinct blocks.
4. No static duplicate read: the reads have distinct constant addresses.
5. No error-only subcircuit.

## 6. Native points

The listed native points are exactly the 2 points returned by `costs.native_points()`, both at `10^9`, with
`T = ⌈10^9 / s³⌉`:

| label | `(k, β, T)` | `n0` | `m` | `G_Q` | `G_R` | `W` | `C` | `L` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `tc1e9_k16_b7_T477` (headline) | (16, 7, 477) | 1,000,341,504 | 2,048 | 7,710 | 6,143 | 5,026,756,608 | 4,096 | 13,853 |
| `tc1e9_k9_b8_T60` | (9, 8, 60) | 1,006,632,960 | 2,304 | 5,554 | 6,911 | 5,046,531,840 | 4,608 | 12,465 |

`S = P = n0` at both points. `G_A = 4,026,415,104` at the headline (`|Π| = 98`) and `4,039,898,880` at `(9, 8, 60)`
(`|Π| = 24`). No direct sums are nominated.

## 7. Relation to published work, and what is new

- **Source.** The algebra is the polynomial view of two-server PIR. The database is encoded as a cubic over GF(2),
  the two servers evaluate the polynomial's formal partial derivatives at two points that differ by the encoding
  of `i`, and Lemma A recombines them. This is the mechanism behind the `O(n^{1/3})` two-server schemes of
  Chor–Goldreich–Kushilevitz–Sudan (the cube) and of Beimel–Ishai–Kushilevitz–Raymond and Woodruff–Yekhanin
  (degree-3 polynomials with derivatives).
  - With all `C(m, 3)` triples one would get `m ≈ (6n)^{1/3}`.
  - The cube uses only the `m³/27` triples with one coordinate in each of three fixed groups: `m = 3n^{1/3}`.
- **What is new here.** A concrete middle ground with cheap, exactly counted circuits:
  - `k` groups of `2^β` coordinates, with the support of an index = one coordinate in each group of a colex-ordered
    group triple. This uses a `6·C(k, 3)/k³` fraction of all group triples (`0.82` for `k = 16`, `0.69` for
    `k = 9`) instead of `2/9`, so `m` falls from `3n^{1/3}` to about `2.05n^{1/3}` (`k = 16`).
  - The index fields stay wiring, the block field is decoded once, and the per-group enable and offset logic costs
    `O(T + kβ)` gates.
  - The one-hot support vector that the query circuit computes anyway is kept as client state, so reconstruction
    is a plain inner product: `3m − 1` gates, with no second decoder.
  - The server is the cube's server applied block by block, with shared row masks.
  - All counts are exact; the functions are checked exactly, and no-padding is certified at the listed points.
- **Regime.** Storage `S = n` (every storage budget, `σ = 1` included) and server work `≈ 5n`, at `n = 10^9`
  (cube: `C = 6,004`, `L = 15,621`):
  - `C = 4,096` and `L = 13,853`: `C −32%`, `L −11%`, `C·L −39%`;
  - or `C = 4,608` and `L = 12,465`: `C −23%`, `L −20%`, `C·L −39%`.
