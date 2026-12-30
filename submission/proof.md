# Triple cubes: two-server PIR from a k-partite triple system (generalised CGKS cube), `C = 4,608`, `L = 13,413` at `n = 10^9`

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the circuits described.
> `costs.py` evaluates the cost theorem (§5), builds every circuit with the procedures of §4, and checks counts,
> functions and the no-padding certificates on small cases and at the listed points (§4.7). Two native points are
> listed at `10^9`. The scored headline is `(k, β, T) = (9, 8, 60)`, with `n0 = 60·2^24 = 1,006,632,960 ≥ 10^9`,
> which the board serves at `n = 10^9` by padding (rules §5.1).

Notation. `w = 32768 = 2^15`. `bitlen(M)` is the number of binary digits of `M ≥ 1`. `[a, b)` is an integer
interval and `⊕` is XOR. `C(k, 3) = k(k − 1)(k − 2)/6`. A *literal* is a wire or its negation. Negations of
internal wires are absorbed into the 4-bit truth table of the consuming two-input gate, so **no circuit below
contains a standalone NOT gate**.

## 0. The theorem

**Parameters.** Integers `k ≥ 3`, `β ≥ 1` and `T` with `C(k − 1, 3) < T ≤ C(k, 3)`. Put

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

and, for the client, `G_Q = Γ_Q(k, β, T)` and `G_R = Γ_R(k, β, T)`. These are the gate counts of the
deterministic circuits `QUERY` (§4.3) and `RECON` (§4.6). `costs.py` computes them exactly by building the
circuits (`client_counts`), and §4 accounts for every gate. Hence

    W = w·N + G_A,   S = n0,   C = 2m,   L = Γ_Q + Γ_R,   P = n0.

**Range.** Every integer triple with `k ≥ 3`, `β ≥ 1` and `C(k − 1, 3) < T ≤ C(k, 3)`. The lower bound makes every
one of the `k` groups occur in a block. For `n0 < w` the single block is partly beyond `S_j`, as in the cube scheme.

**Scored instance `(k, β, T) = (9, 8, 60)`.** Here `s = 256`, `m = 2304`, `n0 = 1,006,632,960`, `N = 30,720`,
`ℓ = 30` and `|Π| = 24`. The pairs are `(c, b)` with `1 ≤ b < c ≤ 7` (21 pairs) and `(8, 1), (8, 2), (8, 3)`; the
last block is `t = 59 = (8, 3, 0)`.

| | `S` | `R = B` | `U` | `G_A` | `G_P` | `C_q` | `C_a` | `G_Q` | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| each server | 1,006,632,960 | 30,720 | 1,006,632,960 | 4,039,898,880 | 0 | 2,304 | 2,304 | | |
| client | | | | | | | | 5,554 | 7,859 |

    W = 5,046,531,840    S = 1,006,632,960    C = 4,608    L = 13,413    P = 1,006,632,960.

The server count is `G_A = 60·(4·2^24 + 3·2^16 − 3·2^8) + 24·2^16 + (180 − 9)·2^8 = 4,038,282,240 + 1,572,864 +
43,776`. The reconstruction count is `G_R = 477 + 2304 + 9·565 + 9 + 8 − 24`:
- 477 gates of the index decoder (§4.2);
- 2304 XORs;
- nine range selectors `RSEL(256) = 565`;
- 9 gating ANDs and 8 final XORs;
- minus the 24 gates of one low decoder `RDEC(15)` that two selectors share. Groups 7 and 8 occur only as role 1,
  so their offset wires are the same index wires.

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

**Query.** The client draws `m` fair coins `z ∈ {0,1}^m` and sends

    q_1 = z,    q_2 = z ⊕ 1_{supp(i)}.

**Answer (server `j`, query `q = q_j`).** The server reads all `N` blocks and outputs `A(q) ∈ {0,1}^m` with

    A_u(q) = ⊕_{i' : u ∈ supp(i')} x_{i'} · ∏_{v ∈ supp(i') ∖ {u}} q_v.

So `A_u` is the formal partial derivative at `q` of the cubic `F(Y) = ⊕_{i'} x_{i'} ∏_{v ∈ supp(i')} Y_v`. It is
computed by the circuit of §4.4.

**Client state.** The client keeps the `ℓ` index wires; the coins are not needed for reconstruction.

**Reconstruction.** `y = A(q_1) ⊕ A(q_2)` (`m` XORs), and the output is `⊕_{u ∈ supp(i)} y_u`, computed by the
circuit of §4.6.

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

The servers use no coins. Server `j`'s view is `x` (independent of `i`) and `q_j`, of which its reads and answer are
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

Mechanically, `costs.py` mode `client_test` (§4.7) checks `RDEC(M)` on its own: count `= F(M)` for every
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
block-field wires. Every OR gate built below is appended to `P` and entered in `K` (with its complement).

*`COVER(S, U)`*, for cell sets `S ⊆ U` (the cells outside `S` that lie in `U` are don't-cares):
- if `U = [0, T)`, the result is the constant 1; this case arises only for `A_g = [0, T)`;
- if `S ∈ K`, the result is that literal (no gate);
- otherwise, cover `S` greedily. Let `Rem := S`. While `Rem ≠ ∅`, choose the piece `W ∈ P` with `W ∩ Rem ≠ ∅` and
  `W ⊆ U ∖ (S ∖ Rem)`, maximising first `|W ∩ Rem|`, then `|W|`, then minimising the least cell, then taking the
  earliest piece; then `Rem := Rem ∖ W`. A suitable piece always exists, because the single cells are pieces.
- OR the chosen pieces left to right. After each OR, if the partial union is already in `K`, that literal is used
  (no gate); otherwise a new OR gate is built and recorded.

The result's cell set lies between `S` and `U`. In the query circuit every call has `U = S`, so the result is
exactly `S`.

*Construction.* For `g = 0, 1, …, k − 1` in this order:
1. `b_g := COVER(A_g, A_g)`.
2. If `ρ_g = 1`, with the one role `r`, then `o_g` is the `β` index wires `[σ_r, σ_r + β)` (wiring).
3. If `ρ_g ≥ 2`:
   - for each role of `g`, in increasing shift order, `c_{g,r} := COVER(R_{g,r}, U_{g,r})`, with `U_{g,r} =
     R_{g,r}` in the query circuit and `U_{g,r} = R_{g,r} ∪ ([0, T) ∖ A_g)` in the reconstruction circuit;
   - bit `p` of `o_g` is the left-to-right OR chain of `c_{g,r} ∧ i_{σ_r + p}` over the roles of `g` in increasing
     shift order. That is `ρ_g` ANDs and `ρ_g − 1` ORs per bit, minus any gate that already exists (merged).

*Function.* Let `i` be valid with block `t`.
- Since `Λ(b_g) = A_g`, `b_g = [g ∈ t]`.
- If `g ∈ t` in role `r`: `t ∈ R_{g,r} ⊆ Λ(c_{g,r})`, and for the other roles `r'` of `g`,
  `t ∉ Λ(c_{g,r'})`, because `t ∈ A_g` lies outside the don't-care part and in no other role set of `g`. So
  `o_g = o_r`, the offset of `g`.
- If `g ∉ t`: in the query circuit every `c_{g,r}` is 0 at `t`, so `o_g = 0` whenever `ρ_g ≥ 2`. In the
  reconstruction circuit `o_g` is unspecified there, and it is used only together with `b_g = 0` (§4.6).

*Count.* The gates of `DEC` are:
- the `F(T − 1)` gates of the cell decoder;
- the OR gates built by `COVER`;
- the AND and OR gates of the offset chains.

`costs.py` builds them exactly as described. At the scored instance, `DEC` has 530 gates in the query circuit and
477 in the reconstruction circuit, of which `F(59) = 84` are cell-decoder gates. There `ρ_g = 1, 2, 3, 3, 3, 3,
2, 1, 1` for `g = 0..8`.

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

*Query circuit `QUERY`.* Inputs are the `ℓ` index wires and the `m` coins.
- Build `DEC` (query version).
- For each group, `E_g = EDEC_β(o_g; b_g)`, in the inside variant iff `ρ_g ≥ 2`. When `ρ_g ≥ 2`, every `c_{g,r} ⊆
  A_g`, so `o_g = 0` whenever `b_g = 0`.
- Output `q_1 = z` (wiring) and `q_2` with `q_{2,(g,o)} = z_{(g,o)} ⊕ E_{g,o}`: `m` XOR gates.

By §4.2, `E_{g,o} = [g ∈ t ∧ o = offset of g] = [(g, o) ∈ supp(i)]`, so `q_2 = z ⊕ 1_{supp(i)}`.

`Γ_Q` is the number of gates of this circuit: 5,554 at the scored instance (530 in `DEC`, 2,720 in the nine
enabled decoders, 2,304 XORs) and 7,710 at `(16, 7, 477)`. `costs.py` (mode `client_test`) checks the query function
on every valid index and every coin vector at 18 small instances (§4.7). It also checks `EDEC` alone: function on
every input for `b ≤ 10` in all three variants, and an exhaustive replacement scan for `b ≤ 6`.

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

*No removable gate.* The arguments of the cube scheme apply block by block, because every block is a complete cube
whose query vectors `(s^1, s^2, s^3)` range over all of `{0,1}^{3s}` independently of the database. They are:
- the AND tables;
- chain XORs with the other terms zeroed;
- masks observed through `P^1`;
- distinct linear forms at the all-ones query.

Two points are new.
- A shared mask `μ_ρ` is observed through any one of its blocks.
- An accumulation XOR `g' = u ⊕ τ` (`u` the earlier blocks' contributions, `τ` this block's) takes all four
  values of `(u, τ)` when the database bits of the two parts are chosen independently, with all other blocks' bits
  zero. This separates it from `0, 1, u, ¬u, τ, ¬τ`, and the difference reaches the output through the rest of the
  chain.

For a fixed query, every gate is either a query-only bit (a mask) or an XOR-linear form in the database bits. Forms
from different blocks have disjoint supports, and accumulated forms are unions over distinct block sets. So no
gate equals another existing wire or its negation. The cube scheme's exceptions (row sum vs `P^2` and `P^3` terms
of the same row, and row-sum AND vs `P^1` AND) are separated, as there, by queries with a zero bit.

No answer bit is ignored: `A_{(g,o)}` is used when `(g, o) ∈ supp(i)`. No two answer bits are equal on every
execution: they have different supports at the all-ones query.

`costs.py` (mode `server_test`) runs the answer circuit with its read nodes at 18 small instances.
- It evaluates the circuit symbolically on every query vector (3,000 random ones when `m > 12`) and checks that
  every output is exactly the linear form of §1, so the answer is right for **all** databases.
- It checks the correctness identity of §2 as linear forms for every index and every coin vector (when
  `n0·2^m ≤ 6·10^5`).
- It checks `G_A` and `R_j`.
- It runs a single-gate replacement scan over every query and database (when `m + n0 ≤ 16`), or over 4,000 random
  (query, database) pairs.
- With `(k, β, T) = (3, 5, 1)` and `(4, 5, 3)` (`n0 = w` and `3w`), it builds the circuit with `N = 1` and 3 read
  nodes and evaluates it on random databases against the formula.

At the listed points, `test_listed` recomputes `G_A` term by term: rows, `P^2`, `P^3`, masks over `Π`, `P^1` and
accumulation.

### 4.5 The range selector `RSEL(d)`: `2d + 2G − 3 + F(2^λ − 1) − [d mod 2^λ = 1]` gates

Input: `y ∈ {0,1}^d` (`d ≥ 2`) and `v ∈ [0, d − 1]` on `k = bitlen(d − 1)` wires; output `y_v`. Let
`λ = ⌈k/2⌉`, `G = ⌈d / 2^λ⌉` (groups of `2^λ` consecutive elements, the last of `e = d − 2^λ(G − 1) ∈ [1, 2^λ]`
elements), `lo = v mod 2^λ`, `hi = ⌊v / 2^λ⌋ ∈ [0, G − 1]` (`hi` has `k − λ` wires, and `bitlen(G − 1) = k − λ`).

- Low decoder `RDEC(2^λ − 1)` on the `λ` low wires: `F(2^λ − 1)` gates, `B_l = [lo = l]`. (`G ≥ 2` for `k ≥ 2`
  because `d − 1 ≥ 2^{k−1} ≥ 2^λ`; so group 0 is complete and `lo` takes every value.)
- Inner sums: for each group `g` with `e_g` elements, `I_g = ⊕_{l < e_g} (B_l ∧ y_{g 2^λ + l})` (a chain):
  `2 e_g − 1` gates. **Exception:** if the last group has a single element (`e = 1`, `G ≥ 2`), then
  `I_{G−1} = y_{(G−1) 2^λ}` (a wire, no gate): when `hi = G − 1` the only valid `lo` is 0. Total
  `Σ_g (2 e_g − 1) − [e = 1] = 2d − G − [d mod 2^λ = 1]` (`e = 1` iff `d mod 2^λ = 1`; for `k = 1`, `d = 2`,
  `λ = 1`, `G = 1`, `e = 2`).
- Mux tree on `hi`: level `j = 0, 1, …` uses wire `v_{λ+j}`; the current list `L` is replaced by
  `MUX(v_{λ+j}, L[2u], L[2u+1])` for `u < ⌊|L|/2⌋`, followed by `L[|L| − 1]` if `|L|` is odd; until one element
  remains. `MUX(s, u, v) = u ⊕ (s ∧ (u ⊕ v))` has 3 gates; each multiplexer removes one list element, so there are
  `G − 1` of them: `3(G − 1)` gates. (Element `m` of the list at level `j` covers `hi ∈ [m 2^j, (m+1) 2^j)`; the
  number of levels is `bitlen(G − 1) = k − λ`, so every `hi` wire is used.)

Total `F(2^λ − 1) + 2d − G − [d mod 2^λ = 1] + 3(G − 1) = RSEL(d)`. Function: `B_l ∧ y` selects `lo`, the mux
tree selects `hi` (a leftover element at level `j` is only reached by `hi` with bit `j` equal to 0, since its
sibling range would exceed `G − 1`), so the output is `y_v` for every valid `v`; for fixed `v` it is XOR-linear
in `y`.

*No removable gate.* Fix `v = 2^λ g + l`. The path from a gate of group `g` to the output passes only through
its chain and the multiplexers selected by `hi = g`, which pass their selected input unchanged.
- AND `τ = B_l ∧ y_p` (`p = 2^λ g + l`): `v = p` with `y_p = 0` separates it from `1`, `B_l`, `¬y_p`; with
  `y_p = 1` from `0`, `¬B_l`; `v = 2^λ g + l'`, `l' ≠ l` (valid: if `g` is the last group with `e ≥ 2`, take
  `l' ∈ [0, e − 1] \ {l}`; otherwise any `l'`), `y_p = 1`, other bits 0: `τ = 0` separates it from `y_p`. The
  exception group (`e = 1`) has no AND.
- Chain XOR `g' = s ⊕ τ` (`s` = XOR of the terms `l' < l`): `(s, τ) = (0,1)`, `(0,0)`, `(1,0)` are realised by
  `v = p, y_p = 1`; `v = p, y = 0`; `v = 2^λ g + l'`, `l' < l`, `y_{2^λ g + l'} = 1` (others 0), and separate
  `g'` from all six replacements (as in the full-domain case).
- Decoder gates: by Lemma 2 a replacement changes some `B_l` at some `lo = l'`; with `v = l'` (group 0, complete)
  and `y_l = 1` the output changes.
- Multiplexer gates `g1 = u ⊕ v'`, `g2 = s ∧ g1`, `g3 = u ⊕ g2` (output `g3 ∈ {u, v'}`): both subtrees contain a
  valid `hi` value and are XOR-linear in disjoint parts of `y`, so `(s, u, v')` can be set to any value with the
  bits above selecting this multiplexer: `g1` vs `0, u, ¬u, ¬v'`: `s = 1`, `(u, v') = (0,1), (1,0), (0,0), (1,1)`;
  `g1` vs `1, v'`: `s = 1`, `(1,1)`, `(1,0)`; `g2` vs `0, ¬s`: `(s,u,v') = (1,0,1)`; `g2` vs `1, s, ¬g1`:
  `(0,0,0)`, `(1,0,0)`, `(0,0,0)`; `g2` vs `g1`: `(0,0,1)`; `g3` vs `0, 1, u, ¬u, g2, ¬g2`: `(0,1,0)`, `(0,0,0)`,
  `(1,0,1)`, `(0,0,0)`, `(0,1,0)`, `(1,0,0)`.
- *Other existing wires.* For fixed `v` every gate is a function of `v` only (decoder, Lemma 2b) or an
  XOR-linear form in `y` whose coefficients depend on `v`; the chain value after `l` terms of group `g` is
  `[hi = g ∧ lo < l]·y_v` (on valid `v`), a multiplexer output covers a distinct dyadic range of `hi`, `g1` is the
  only gate of its multiplexer that depends on both subtrees independently of `s`; all these maps are distinct and
  none is a constant or a negation of another.

`costs.py` (mode `client_test`) checks the count for `d = 2..300` and `d = 2^9, …, 2^12`, the function on every `v`
for `y = 0` and every unit vector `y` for the same `d`, and an exhaustive replacement scan over every
`y ∈ {0,1}^d` and every valid `v` for `d ≤ 12` (covering `G = 1`, odd list lengths in the mux tree, and `e = 1`:
`d = 5, 9`). Here the selector is only used with `d = 2^β`.

### 4.6 Reconstruction: `G_R = Γ_R(k, β, T)`

*Circuit `RECON`.* Inputs are the two answers `A^1 = A(q_1)` and `A^2 = A(q_2)` (`m` bits each) and the `ℓ` index
wires.
1. Build `DEC` (reconstruction version, §4.2: role sets with don't-cares outside `A_g`).
2. `y_u = A^1_u ⊕ A^2_u`: `m` XORs.
3. For each group `g`, `r_g = RSEL(s)(y_{(g,·)}, o_g)` (§4.5, on the `β` literals `o_g`). If `b_g` is not the
   constant 1, `r_g := b_g ∧ r_g` (one AND).
4. The output is the left-to-right XOR of `r_0, …, r_{k−1}`: `k − 1` gates.

Selectors whose offset literals are the same wires share their low decoders (merged gates).

*Function.* For valid `i` with block `t`:
- for `g ∈ t`, `b_g = 1` and `o_g` is the offset of `g`, so `r_g = y_u` with `u` the coordinate of `g` in
  `supp(i)`;
- for `g ∉ t`, `b_g = 0` and `r_g = 0`.

So the output is `⊕_{u ∈ supp(i)} y_u`, which is `x_i` by §2.

`Γ_R` is the number of gates: 7,859 at the scored instance (the breakdown is in §0) and 9,257 at `(16, 7, 477)`.

*Why the role sets have don't-cares here.* In `RECON`, `o_g` matters only where `b_g = 1`. In the query circuit,
an inside-variant decoder output `v_top` is not gated by `b_g`, so the role sets must be exact there. Covering with
don't-cares lets `COVER` use coarser existing wires. Without it, a fine cell wire whose replacement by a coarser
one changes only don't-care cells would be removable (§4.7).

### 4.7 No-padding certificates and tests (rules §5, §8.5)

**Index-only wires: exact distinctness (BDD certificate).**
- In `QUERY` and in `RECON`, every gate that depends only on the index wires is assigned its canonical reduced
  ordered BDD over the `ℓ` index bits, restricted to the valid indices `i < n0` (conjunction with the BDD of
  `[i < n0]`).
- `costs.py` (`distinct_index_wires`) checks that every reachable such gate is non-constant on the valid indices.
- It checks that each one differs from every other such wire and from every index literal, and from their
  negations, on the valid indices.

Canonical BDDs are equal iff the functions are equal, so this is an exact proof over all `n0` valid indices. It runs
at every listed point and at every small instance.

**Wires that depend on coins or answers.**
- In `QUERY`, the only gate that reads coin `z_u` is `q_{2,u} = z_u ⊕ E_u`. It is not constant, it differs from
  `z_u` and `¬z_u` (vary `i`) and from `E_u` and `¬E_u` (vary `z_u`), and no other wire depends on `z_u`.
- In `RECON`, `y_u` is the only gate on `A^1_u` and `A^2_u`. For fixed `i`, every later gate is an XOR-linear form
  in `y` with coefficients that depend on `i`:
  - for selector gates, as in §4.5;
  - `b_g ∧ r_g` and the final XORs have supports in distinct groups.

  So distinct gates differ as functions, and none equals a negation or a constant. This is the selector argument
  of §4.5 applied group by group, with the index-only gates covered by the BDD certificate.

**Removable gates: witnessed scans.** For every listed circuit, `costs.py` (`fault_scan`) takes every reachable gate
and each replacement in `{0, 1, a, ¬a, b, ¬b}` (`a`, `b` its inputs). For each, it finds an execution in an explicit
list of **valid** executions on which some output changes. The scan uses bit-sliced evaluation with event-driven
propagation. Every execution in the lists is valid, so a witness proves that the replacement changes an output: a
sampled scan that witnesses every gate is conclusive.
- *Query executions:*
  - for every coordinate `(g, o)`, an index whose block contains `g` with offset `o` (other offsets and the block
    random);
  - for every block, the offsets `(0, 0, 0)`, `(s − 1, s − 1, s − 1)` and, for each role, that role's offset
    `s − 1` with the others 0;
  - per-block random offsets;
  - random coins.
- *Reconstruction executions* (real protocol executions `(x, i, z)`, the answers computed from an explicit sparse
  database with `answers_sparse`):
  - F1: `z = e_u` for one coordinate `u` of `supp(i)`, with random database bits on the line through `u`
    (`A^1 = 0`, `A^2` = the line). Run once with `x_i = 1` forced, once with `x_i = 0` forced, and once with the
    two queries swapped, for every coordinate `(g, o)`.
  - F2: `z = e_u + e_{u'}`, where `u` and `u'` are two coordinates of the same group, one of them in `supp(i)`.
    This gives answers `(p, q, q)` on the three coordinates of `supp(i)`.
  - F3: `z = 0` with `x_i = 1`, giving `(p, p, p)`.
  - F4: random `z` with a random sparse database.
  - F5: for every block `t` and every group `g'` outside it, `z = e_u + e_v`, where `u ∈ supp(i)` and
    `{g', group(u), group(v)}` is a block, with the database dense or random on the line through `g'`. This gives
    `y ≠ 0` on the foreign group `g'`, so a wrongly enabled `b_{g'}` shows.
  - F0: `x = 0`.

At both listed points every gate of `QUERY` and of `RECON` is witnessed for all six replacements:
- `(9, 8, 60)`: 2,964 query executions and 9,065 reconstruction executions;
- `(16, 7, 477)`: 5,864 and 18,035.

**Small instances.** These are 18 shapes `(k, β, T)`: `(3,1,1)`, `(4,1,2..4)`, `(5,1,5)`, `(5,1,7)`, `(5,1,10)`,
`(6,1,11)`, `(6,1,17)`, `(4,2,3)`, `(4,2,4)`, `(5,2,6)`, `(5,2,9)`, `(6,2,12)`, `(7,1,23)`, `(7,1,35)`, `(3,3,1)` and
`(4,3,2)`. They include `T = 1` (no index decoder, every `b_g = 1`), groups in every block, every `ρ_g ∈ {1, 2, 3}`
and offsets of 1 to 3 bits. On them, mode `client_test` checks:
- the query function on every valid index and every coin vector, or 4 random coin vectors per index when
  `n0·2^m > 3·10^5`;
- an exhaustive single-gate replacement scan of `QUERY` over these executions;
- the BDD certificate for both circuits;
- the reconstruction output `= x_i` and a replacement scan of `RECON` over real executions: exhaustive over
  `(x, i, z)` when `n0 + m ≤ 14`, otherwise the families above plus 3,000 random executions;
- `G_Q` and `G_R` against `client_counts`.

**Honest scope.** The construction of §4.2 is not irredundant at every point of the range. At the two unlisted
shapes `(5, 1, 7)` and `(5, 2, 6)`, `RECON` keeps one cell-decoder gate whose replacement by its high-decoder input
only adds cells in don't-care regions. There the reconstruction scan is skipped and only the function is checked.
No listed point has such a gate: at both listed points every gate is witnessed, and both listed points pass the BDD
certificate. The theorem's counts are exact for the construction at every point of the range. Only the listed
points are claimed to be padding-free (rules §5: "a theorem whose stated range contains padded instances can be
true, but those instances cannot be listed").

**Modes** (initial runs, each under 120 s and 512 MB):
- `client_test` (about 47 s, 175 MB): `RDEC` (count `= F(M)` for `M < 3000` and the listed decoder sizes; function
  for `M ≤ 1100`; scan for `M ≤ 130`), `RSEL`, `EDEC`, and the small-instance client tests above;
- `server_test` (about 61 s, 170 MB): the answer tests of §4.4 and the full listed-point certificate of
  `(9, 8, 60)` (query and reconstruction circuits built and counted, BDD certificates, witnessed scans, server count
  term by term);
- `listed_test` (about 45 s, 195 MB): the same certificate for `(16, 7, 477)`. It prints the listed points at
  `10^9` as checker records, headline first;
- `size` prints the listed points at `10^9`.

`small_case_test()` (the Python function) runs all of the above.

## 5. The cost theorem

Collecting §4, each server has:
- `S_j = n0`, `R_j = B_j = N` and `U_j = n0`;
- `G_A,j = T(4s³ + 3s² − 3s) + |Π| s² + (3T − k) s` and `G_P,j = 0`;
- `C_q,j = C_a,j = m`.

The client has `G_Q = Γ_Q(k, β, T)` and `G_R = Γ_R(k, β, T)`, the gate counts of the circuits of §4.3 and §4.6. Both
servers are identical, so

    W = w N + G_A,   S = n0,   C = 2m,   L = Γ_Q + Γ_R,   P = n0,

with perfect correctness and privacy, exactly, for every `(k, β, T)` in the range. `costs.py` evaluates exactly
these quantities (`point_of`, `GA_formula`, `client_counts`).

**No padding (rules §5), for the listed points.**
1. Every stored bit is used (§4.4).
2. Every query bit is used. Query bits are independent coins or `z_u ⊕ E_u`, never equal to one another on every
   execution. Answer bits are used and pairwise distinct (§4.4).
3. No removable gate or read: §4.1, §4.4 and §4.5, and the certificates of §4.7. The `N` reads are the only access
   to distinct blocks.
4. No static duplicate read: the reads have distinct constant addresses.
5. No error-only subcircuit.

## 6. Native points

The listed native points are exactly the 2 points returned by `costs.native_points()`, both at `10^9`, with
`T = ⌈10^9 / s³⌉`:

| label | `(k, β, T)` | `n0` | `m` | `G_Q` | `G_R` | `W` | `C` | `L` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `tc1e9_k9_b8_T60` (headline) | (9, 8, 60) | 1,006,632,960 | 2,304 | 5,554 | 7,859 | 5,046,531,840 | 4,608 | 13,413 |
| `tc1e9_k16_b7_T477` | (16, 7, 477) | 1,000,341,504 | 2,048 | 7,710 | 9,257 | 5,026,756,608 | 4,096 | 16,967 |

`S = P = n0`. For `(16, 7, 477)`: `|Π| = 98` and `G_A = 4,026,415,104`. No direct sums are nominated.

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
    group triple. This uses a `6·C(k, 3)/k³` fraction of all triples (`0.69` for `k = 9`) instead of `2/9`, so `m`
    falls from `3n^{1/3}` (cube) to about `2.3n^{1/3}`.
  - The index fields stay wiring, the block field is decoded once, and the per-group enable and offset logic
    (`DEC`, `EDEC`, gated selectors) costs only `O(T + kβ)` gates beyond the per-coordinate `≈ 5.4` gates of the
    cube's client.
  - The server is the cube's server applied block by block, with shared row masks.
  - All counts are exact; no-padding is certified at the listed points.
- **Regime.** Storage `S = n` (every storage budget, `σ = 1` included) and server work `≈ 5n`, at:
  - `C = 4,608` and `L = 13,413` at `n = 10^9` (cube: `6,004` and `15,621`): `C −23%`, `L −14%`, `C·L −34%`;
  - `C = 4,096` and `L = 16,967` at the second point: `C −32%`.
