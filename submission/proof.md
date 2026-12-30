# Chained XOR tables, storage-optimal composition: two-server PIR with `W = 0.80·n` within `S ≤ 2n`, perfect

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the circuits
> described. `costs.py` evaluates the cost theorem (§5), builds the query, preprocessing, answer and
> reconstruction circuits with the procedures of §4, and checks counts and functions on small cases (§4.6). It
> lists native points `n0 = 10^k` (`k = 9..24`) for several group compositions. The scored point is `n0 = 10^9`
> with the composition `C(2, 6103)` (1 + 6,104 groups of 2 + 6,103 groups of 3), the one that minimises `W`
> subject to `S ≤ 2n`.

Notation. `w = 32768 = 2^15`. `bitlen(M)` is the number of binary digits of `M ≥ 1`. `[a, b]` is an integer
interval, `⊕` is XOR, `e_t` is a unit vector. A *literal* is a wire or its negation. Negations of internal wires
are absorbed into the truth table of the consuming two-input gate, so **no circuit below contains a standalone NOT
gate**.

## 0. The theorem

**Theorem.** Let `n0 > 2w` be an integer, `N = ⌈n0 / w⌉` and `r = n0 − (N − 1)·w ∈ [1, w]`. Let
`(g_0, g_1, …, g_{G−1})` be any **composition** of `N` (positive integers with sum `N`) with `G ≥ 2` parts whose
last part is `g_{G−1} ≥ 2`. Put

    T = 1 + Σ_{k<G} (2^{g_k} − 1)   (number of storage blocks).

There is a two-server PIR scheme for databases of `n0` bits with **perfect correctness** and **perfect privacy**
(`ε_c = ε_p = 0`). Its circuits have, for each server `j ∈ {1, 2}` (both servers are identical):

| Quantity | Value |
|---|---|
| `S_j` | `T·w` |
| `R_j` | `G` |
| `B_j` | `G` (exact worst case) |
| `U_j` | `G·w` (exact worst case) |
| `G_A,j` | `(G − 1)·w` |
| `G_P,j` | `w·(T − 1 − g_0) − 2^{g_{G−1} − 1}·(w − r)` |
| `C_q,j`, `C_a,j` | `N`, `w` |

For the client, `G_Q = F(N − 1) + N` and `G_R = 98,861`, where `F` is the exact recursion

    F(1) = 0,   F(2) = 1,
    F(M) = F(2^κ − 1) + F(⌊M / 2^κ⌋) + (M + 1) − [M mod 2^κ = 0]   for M ≥ 3,  κ = ⌊bitlen(M)/2⌋

(the gate count of the range decoder of §4.1; `F(255) = 304`). Hence

    W = w·(2G − 1),   S = T·w,   C = N + w,   L = F(N − 1) + N + 98,861,   P = S + G_P,j.

**Range.** Every `n0 > 2w` and every composition as above. There is no other side condition.

**Executable form.** `costs.py` takes a composition as a run-length list `[(size, count), …]` in group order. Every
composition has one. `check_runs` validates the conditions above. `costs_of_runs(n0, runs)` evaluates the table
above for **any** valid composition, and `build_preprocess(n0, runs)` and `build_answer(n0, runs)` build the
circuits of §4 for any valid composition. The tests (§4.6) run these on compositions both inside and outside the
listed family.

**Listed compositions.** The native points use the family `C(g, a)` (`g ≥ 1`, `a ≥ 0`; function `composition`).
The last `a` groups have `g + 1` blocks. The remaining `M = N − (g + 1)a` blocks form `⌈M/g⌉` groups of `g`
blocks, except the **first**, which has `g_0 = M − g(⌈M/g⌉ − 1) ∈ [1, g]` blocks. ("Uniform `g`" is `C(g, 0)`.) A
short group is placed first, never last, so the last group always has `≥ 2` blocks when `g ≥ 2` or `a ≥ 1`.

**Scored instance `n0 = 10^9`, composition `C(2, 6103)`.** `N = 30,518` and `r = 18,944`. With `a = 6,103`
groups of 3 blocks, `M = 30,518 − 3·6,103 = 12,209` blocks remain, forming `⌈M/2⌉ = 6,105` groups: a first group of
`g_0 = 1` block and 6,104 groups of 2. So `G = 12,208` and the last group has 3 blocks.
`T = 1 + (2^1 − 1) + 6,104·3 + 6,103·7 = 61,035`, and `F(30,517) = 30,968`:

| | `S` | `R = B` | `U` | `G_A` | `G_P` | `C_q` | `C_a` | `G_Q` | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| each server | 1,999,994,880 | 12,208 | 400,031,744 | 399,998,976 | 1,999,874,048 | 30,518 | 32,768 | | |
| client | | | | | | | | 61,486 | 98,861 |

    W = 800,030,720    S = 1,999,994,880    C = 63,286    L = 160,347    P = 3,999,868,928.

Here `G_P = w (61,035 − 1 − 1) − 2^{3−1}(w − 18,944) = 1,999,929,344 − 55,296`. The board serves `n = 10^9` with
this point unchanged (padding conversion, rules §5.1, `n0 = n`). Since `S ≤ 2n`, the point is admissible under the
storage budgets `σ = 2, 4, 16, 64`. Among the listed family `C(g, a)` it has the least `W` with `S ≤ 2n`
(`sigma_optimal(10^9, 2)`); the uniform-2 composition has `W = 999,981,056` and `S = 1,500,053,504`.

## 1. The scheme

**Index.** `i ∈ [0, n0 − 1]` arrives on `ℓ = ⌈log₂ n0⌉ = 15 + bitlen(N − 1)` wires (as `n0 − 1 = (N−1)w + (r−1)`,
`N ≥ 3`). The low 15 wires are the copy number `c = i mod w`; the others are the data-block number
`t = ⌊i/w⌋ ∈ [0, N − 1]`. Both are wiring. The client keeps the `ℓ` index wires (client state, wiring to the
reconstruction circuit). The query circuit uses only `t`.

**Data blocks and groups.** `x_u` (`u ∈ [0, N − 1]`) is the `w`-bit string of database bits
`u w, …, u w + w − 1`, where positions `≥ n0` count as 0 (only `x_{N−1}` has such positions, `p ≥ r`). With
`s_k = g_0 + ⋯ + g_{k−1}`, **group** `k ∈ [0, G − 1]` consists of the data blocks `s_k, …, s_k + g_k − 1`. The last
group contains `x_{N−1}` together with at least one other block, `x_{s_{G−1}}` (because `g_{G−1} ≥ 2`). Define the
prefix `P_k = ⊕_{u < s_k} x_u` (`P_0 = 0`) and, for `o ∈ [0, 2^{g_k} − 1]`,
`L_k(o) = ⊕_{j : bit j of o is 1} x_{s_k + j}`.

**Layout of `DS_j` (both servers identical): chained tables.** Let `b_0 = 0` and `b_{k+1} = b_k + 2^{g_k} − 1`.
Table `k` occupies the `2^{g_k}` consecutive storage blocks `b_k, …, b_k + 2^{g_k} − 1`, and block `b_k + o` holds

    T_k[o] = P_k ⊕ L_k(o).

Consecutive tables **overlap in exactly one block**. The last entry of table `k` is
`T_k[2^{g_k} − 1] = P_k ⊕ (XOR of group k) = P_{k+1} = T_{k+1}[0]`, so block `b_{k+1}` is both, and the layout is
consistent. The number of blocks is `b_{G−1} + 2^{g_{G−1}} = 1 + Σ_k (2^{g_k} − 1) = T`, all `w` bits stored, so
`S_j = T w`. Block 0 is `T_0[0] = P_0 = 0`, the entry for "no block of group 0 selected". It is read whenever group
0's query bits are all 0, and it feeds the answer (§4.4).

**Preprocessing.** Compute and store the tables (§4.3).

**Query.** The client draws `N` fair coins `z` and sends `q_1 = z` and `q_2 = z ⊕ e_t` (each `N` bits).

**Answer (server `j`, query `q`).** For each group `k`, read node `ρ_k` has constant base `b_k` and offset the
`g_k` query wires `(q_{s_k}, …, q_{s_k+g_k−1})`, an unsigned number with the least significant bit first. So it
reads block `b_k + o_k = T_k[o_k]` with `o_k = Σ_j q_{s_k+j} 2^j`; the address lies in
`[b_k, b_k + 2^{g_k} − 1] ⊆ [0, T − 1]`. The answer is the bitwise XOR

    a = ρ_0 ⊕ ρ_1 ⊕ ⋯ ⊕ ρ_{G−1}.

**Reconstruction.** `y = a^{(1)} ⊕ a^{(2)}`; output `y_c` (§4.5).

## 2. Correctness

`T_k[o] ⊕ T_k[o'] = L_k(o) ⊕ L_k(o') = L_k(o ⊕ o')`: the prefix cancels and `L_k` is linear. For a group not
containing `t`, both servers have the same `o_k`, and the two reads contribute 0 to `a^{(1)} ⊕ a^{(2)}`. If
`t = s_k + j` is in group `k`, the two offsets differ exactly in bit `j`, and the pair contributes
`L_k(2^j) = x_t`. Hence `a^{(1)} ⊕ a^{(2)} = x_t` at every position (for `t = N − 1` at positions `p ≥ r` both
sides are 0). The output is `y_c = x_t[c] = x_i`, since validity of `i` gives `c < r` when `t = N − 1`. This holds
for every database, index and coin vector: `ε_c = 0`.

## 3. Privacy

The servers use no coins. Server `j`'s view is `DS_j` (a function of `x`) and `q_j`; its reads and answer are
deterministic functions of these. `q_1 = z` is uniform. `z ↦ z ⊕ e_t` is a bijection, so `q_2` is uniform for
every `t`. Each server's view has the same distribution for every two indices: `ε_p = 0`.

## 4. Circuits and exact counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free. No circuit
below contains a gate with a constant input, two equal inputs, or a standalone NOT. Distinct gates have distinct
(truth table, input pair), so no two merge. Every gate feeds an output.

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

Mechanically: `costs.small_case_test()` checks Lemma 2 for the query circuit at every `N ≤ 10`, and the shipped
scanner in `full=True` mode (replacement by every existing non-descendant wire and its negation) finds nothing
for the query circuit at every `N = 2, …, 64` (§4.6; the query circuit depends only on `N` and is built by the same procedure as in the telescoping-XOR submission).

### 4.2 Query: `G_Q = F(N − 1) + N`

Inputs: the `h = bitlen(N − 1)` wires of `t ∈ [0, N − 1]` and the `N` coins. `q_1 = z` is wiring. `RDEC(N − 1)`
computes `d_u = [t = u]` (`F(N − 1)` gates), and `q_{2,u} = z_u ⊕ d_u` is one XOR (or XNOR, when `d_u` is a
negated literal, e.g. `N = 2`) per `u ∈ [0, N − 1]`: `N` gates. Total `G_Q = F(N − 1) + N`.

*No removable gate.* An output gate `z_u ⊕ d_u` differs from `0`, `1`, `z_u`, `¬z_u` (vary `t` with `z_u` fixed)
and from `d_u`, `¬d_u` (vary `z_u`). It is the only wire other than the coin `z_u` itself that depends on `z_u`
(coins enter no other gate), so it equals no other existing wire or its negation. A decoder gate: by Lemma 2 its
replacement changes some `d_u` at some valid `t`, hence the output `q_{2,u}` for every `z`; by Lemma 2b it equals
no other wire. Every decoder output `d_u` feeds `q_{2,u}`, so every gate feeds an output.

### 4.3 Preprocessing: `G_P,j = w·(T − 1 − g_0) − 2^{g_{G−1} − 1}·(w − r)`

Inputs: the `n0` database bits. Outputs: the `S_j = T w` stored bits.
- Block 0 is the constant 0 (written, free).
- For `k = 0, …, G − 1`, every position `p` and `o = 1, …, 2^{g_k} − 1` in increasing order, with `j` the top bit
  of `o` and `u = s_k + j`: `T_k[o][p] = T_k[o − 2^j][p] ⊕ x_u[p]`. Here `T_k[0] = T_{k−1}[2^{g_{k−1}} − 1]` (the
  shared block) for `k ≥ 1`, and `T_0[0] = 0`.
- This takes one XOR, except in two wiring cases:
  - (a) `k = 0` and `o = 2^j`, where `T_0[2^j] = x_j` is a database input;
  - (b) `u = N − 1` and `p ≥ r`, where `x_u[p]` is the constant 0 and `T_k[o][p] = T_k[o − 2^j][p]`.

The new entries number `Σ_k (2^{g_k} − 1) = T − 1`. Case (a) removes the `g_0` single-bit entries of table 0.
Case (b) concerns the entries of the last table whose top bit is `g_{G−1} − 1` (data block `N − 1` is the last
block of the last group): there are `2^{g_{G−1} − 1}` of them, each at `w − r` positions. The two cases never
overlap, because the last table is not table 0 (`G ≥ 2`). Hence
`G_P = w (T − 1 − g_0) − 2^{g_{G−1} − 1}(w − r)`. At `10^9`: `32768·45775 − 2·13824 = 1,499,927,552`.

*No removable gate.*
- Every preprocessing wire at position `p` is an XOR-linear form in the bits `x_u[p]`, whose support (set of `u`)
  is the formal set of `T_k[o]`. A gate `T_k[o − 2^j] ⊕ x_u` has two inputs with disjoint non-empty supports
  (`T_k[o − 2^j]` involves only blocks `≠ u`, and it is non-empty because the gate case excludes `o = 2^j` with
  `k = 0`). So its output differs from `0`, `1`, either input and either input's negation on some database.
- The entry sets `P_k ⊕ L_k(o)` are pairwise distinct for distinct storage blocks: for `k < k'`, the set of `k'`
  contains all of group `k`, so equality forces `k' = k + 1`, `o = 2^{g_k} − 1` and `o' = 0`, which is the shared
  block itself. So no gate equals another existing wire (another stored bit, or a database input) or its negation
  on every database.
- Every gate is a stored bit (an output).
- Mechanically (§4.6), every preprocessing gate's input supports are checked disjoint and non-empty, no two gates
  compute the same (form, position), and every stored bit's form is checked against `T_k[o]`.

### 4.4 Answer: `G_A,j = (G − 1)·w`, `R_j = G`, `B_j = G`, `U_j = G·w`

- **Reads.** There are `G` read nodes (base `b_k`, offset the group's `g_k` query wires; `R_j = G`). Table `k`
  covers `[b_k, b_k + 2^{g_k} − 1]`. Two read nodes `k < k'` can address the same block only if `k' = k + 1`,
  `o_k = 2^{g_k} − 1` and `o_{k+1} = 0`. This is not the case on every execution, so there is **no static
  duplicate read**. On the execution with all offsets 0, the `G` addresses `b_k` are distinct, so `B_j = G`
  exactly (worst case).
- **Gates.** Per position `p`, a left-to-right XOR chain of the `G` read wires `ρ_0[p], …, ρ_{G−1}[p]`: `G − 1`
  XORs. Total `(G − 1) w`. (Example: uniform `g = 2`, `n0 = 2w + 1`: `N = 3`, composition `(1, 2)`, `G = 2`,
  `T = 1 + 1 + 3 = 5`. There are two reads (table 0 at blocks 0..1 with offset `(q_0)`, table 1 at blocks 1..4
  with offset `(q_1, q_2)`) and one XOR per position: `G_A = w`, `W = 3w`. Also `G_P = w(5 − 1 − 1) − 2(w − 1) =
  w + 2`: entry `T_1[1] = x_0 ⊕ x_1` costs `w`, and `T_1[2] = x_0 ⊕ x_2` and `T_1[3]` cost 1 each, at position 0
  only.)
- **Used bits.** Every wire of every read node feeds an XOR gate (`G ≥ 2`). The used positions in an execution
  are therefore `w` times the number of distinct blocks read. At most this is `G w`, attained with all offsets 0:
  `U_j = G w` exactly (worst case). Every stored block is read on some execution (every offset value occurs,
  because queries range over `{0,1}^N`), so no stored bit is unused on every execution (rules §5, kind 1).

*No removable gate.* Fix a position `p`. Every valid execution consists of an arbitrary query `q ∈ {0,1}^N` and
an arbitrary database. Over all executions, each wire of position `p` is therefore a Boolean function of the free
variables `(q, x_0[p], …, x_{N−1}[p])` (with `x_{N−1}[p] ≡ 0` if `p ≥ r`). Distinct algebraic normal forms (ANF,
polynomials over GF(2)) are distinct functions. The ANFs are as follows:
- read wire `ρ_k[p] = P_k[p] ⊕ ⊕_j q_{s_k+j}·x_{s_k+j}[p]`, whose quadratic monomials `q_{s_k+j} x_{s_k+j}[p]`
  belong to group `k` only. For `p ≥ r` the monomial of `x_{N−1}` is absent, but every group keeps the monomial of
  its first block `x_{s_k}`, which is never `x_{N−1}` because the last group has at least 2 blocks. So every read
  wire has a non-empty quadratic part at every position;
- chain gate `c_m[p] = ρ_0[p] ⊕ ⋯ ⊕ ρ_m[p]` (`m = 1, …, G − 1`), which contains the quadratic monomials of groups
  `0, …, m`, in particular `q_0 x_0[p]` and the monomial `q_{s_m} x_{s_m}[p]` of group `m`;
- query wires `q_u`, and the constants.

Consequently:
1. `c_m` differs from `0` and `1` (it is non-constant), and from its inputs `c_{m−1}` (or `ρ_0`) and `ρ_m` and
   their negations: `c_m ⊕ c_{m−1} = ρ_m` and `c_m ⊕ ρ_m = c_{m−1}` are non-constant.
2. `c_m` differs from every other existing wire of position `p` and its negation: from `c_{m'}` (`m' ≠ m`)
   because `c_m ⊕ c_{m'}` is a non-empty XOR of read wires, whose quadratic parts are non-empty and disjoint; from `ρ_k` because `c_m ⊕ ρ_k` contains `q_0 x_0[p]` for `k ≠ 0`, and
   for `k = 0` equals `ρ_1 ⊕ ⋯ ⊕ ρ_m`; from `q_u` and constants by degree. Wires of another position `p' ≠ p`
   depend on other database bits, so they differ from `c_m` (set all bits at `p'` to 0 and vary `x_0[p]`, with
   `q_0 = 1`).
3. A change of `c_m` reaches the output: the rest of the chain XORs it with wires that do not depend on `c_m`.

So no answer gate can be replaced by a constant, an input, a negation, or another existing wire without changing
the output on some valid execution. Mechanically, `costs.py` (`test_answer_scan`) builds the cone of `a_p` for
`p = 0` and `p = w − 1` at fourteen small instances and replaces each gate by `0`, `1`, and every non-descendant
existing wire (query wires, read wires, other gates) and its negation. It evaluates on **real executions** (every
query, every database supported on position `p`, with stored values given by the layout), and the output changes
for every replacement.

No answer bit is ignored by the client (`a_p` is used when `c = p`). No two answer bits are equal on every
execution (they depend on different positions).

### 4.5 Reconstruction: `G_R = 98,861`

- `y_p = a^{(1)}_p ⊕ a^{(2)}_p` for `p ∈ [0, w − 1]`: `w = 32,768` XORs.
- *Low decoder:* `RDEC(255)` on the low 8 bits `c_0, …, c_7` of `c`, outputs `B_l = [c mod 256 = l]`:
  `F(255) = 304` gates (`= 256 + F(15) + F(15) = 256 + 24 + 24`).
- *Inner sums:* for each `hh ∈ [0, 127]`, `I_hh = ⊕_{l = 0}^{255} (B_l ∧ y_{256·hh + l})` (left-to-right
  chain): 256 ANDs and 255 XORs, `511` gates; `128 · 511 = 65,408` gates. Then `I_hh = y_{256·hh + (c mod 256)}`.
- *Mux tree:* on the high 7 bits `c_8, …, c_14`, a complete binary tree of `127` two-way multiplexers
  `MUX(s, u, v) = u ⊕ (s ∧ (u ⊕ v))` (3 gates each; level `j` uses select bit `c_{8+j}`, pairing `(2m, 2m+1)`),
  outputs `I_{⌊c / 256⌋} = y_c`: `381` gates.

For each fixed `c` the selector is XOR-linear in `y` and outputs exactly `y_c`; the reconstruction is therefore
determined by its value on the unit vectors `y = e_p`, all `w` of which give `[p = c]`.

Total `G_R = 32,768 + 304 + 65,408 + 381 = 98,861 = 3w + 557`. Every copy number `c ∈ [0, w − 1]` is valid
(`n0 > w`), so the selector is used on its full domain.

*No removable gate.* Fix `c = 256·hh + l`. For every fixed `c` the selector output is `y_c`, and the path from
any gate inside group `hh` to the output passes only through XORs of its chain and through the multiplexers on
the path selected by the high bits of `c`, each of which passes its selected input unchanged; so a change of a
gate of group `hh` at an execution with `⌊c/256⌋ = hh` reaches the output.
- `y_p = a^{(1)}_p ⊕ a^{(2)}_p` (`p = 256 hh + l`): the four values of `(a^{(1)}_p, a^{(2)}_p)` separate it from
  `0, 1`, both inputs and their negations; with `c = p` the output is `y_p`.
- AND `τ = B_l ∧ y_p`: with `c = p` it equals `y_p`; `y_p = 0` separates it from `1`, `B_l` (value 1) and
  `¬y_p`; `y_p = 1` separates it from `0`, `¬B_l` (value 0). With `c mod 256 ≠ l`, `c` in group `hh`, `y_p = 1`
  and all other `y` bits 0, `τ = 0` but `y_p = 1`: separates it from `y_p` (the output then is `y_c = 0`, and
  replacing `τ` by `y_p` flips it).
- Chain XOR `g = s ⊕ τ` (`s` = XOR of the terms `l' < l` of group `hh`, `l ≥ 1`): (s, τ) = (0, 1) — `c = p`,
  `y_p = 1`, other bits 0 — separates `g = 1` from `s`, `¬τ`, `0`; (s, τ) = (0, 0) — `c = p`, `y = 0` — separates
  `g = 0` from `¬s`, `¬τ`, `1`; (s, τ) = (1, 0) — `c = 256 hh + l'` with `l' < l`, `y_{256 hh + l'} = 1`, other
  bits 0 — separates `g = 1` from `τ` and `0`. In each case the output is `g`'s chain value.
- Decoder gates: by Lemma 2 a replacement changes some `B_l` at some low value `l'`; with `c = 256·0 + l'` and
  `y_{l} = 1` (all other bits 0) the inner sum `I_0` and the output change.
- Multiplexer `MUX(s, u, v)` with gates `g1 = u ⊕ v`, `g2 = s ∧ g1`, `g3 = u ⊕ g2` (output `g3`), where `u, v`
  are the outputs of two subtrees (values of `y` in disjoint index ranges, freely settable) and `s` the select
  bit, with the bits above selecting this subtree: `g1` vs `0`/`u`/`¬u`/`¬v`: take `s = 1` and
  `(u, v) = (0, 1), (1, 0), (0, 0), (1, 1)` respectively (output `v` becomes wrong); `g1` vs `1`/`v`: `s = 1`,
  `(u, v) = (1, 1)` resp. `(1, 0)`. `g2` vs `0`, `¬s`: `s = 1, (u, v) = (0, 1)`; vs `1`, `g1`, `¬g1`, `s`: `s = 0`
  with `(u, v) = (0, 0)`, `(0, 1)`, `(0, 0)`, any with `u ⊕ v = 0`, `s = 1` resp. `(u,v)=(0,0)`. `g3` vs `0, 1,
  u, ¬u, g2, ¬g2`: the output itself is `g3 ∈ {u, v}`, and `(s, u, v) = (0,1,·), (0,0,·), (1,0,1), (0,·,·),
  (0,1,0), (1,0,0)` separate it respectively.
- *Other existing wires.* For fixed `c` every gate of the selector is a function of `c` only (decoder gates,
  distinct by Lemma 2b) or an XOR-linear form in `y` with coefficients depending on `c` (each `y_p` enters only
  through `τ_p = B_{p mod 256} ∧ y_p`); two distinct gates have different `(c ↦ linear form)` maps — the chain
  value after `l` terms of group `hh` is `[⌊c/256⌋ = hh ∧ c mod 256 < l]·y_c`, a multiplexer output covers a
  distinct dyadic range of groups, and `g1 = u ⊕ v` is the only gate depending on both of its subtrees without
  the select — so no gate equals another wire or its negation on every execution.

Every gate lies on a path to the output.

### 4.6 Cost script and small-case tests (rules §8.5)

`costs.py` builds the circuits with the procedures `rdec`, `build_query`, `build_preprocess`, `build_answer`,
`build_selector` and `build_reconstruct` (pseudocode = §4.1–4.5, with one code path at every parameter). Its gate
builder absorbs negations into truth tables and merges identical gates. It counts the gates (and read nodes)
reachable from the outputs. All three modes stay below 300 MB of memory (measured peaks: 289 MB and 245 MB).

- `{"mode": "small_case_test"}` (about 14 s):
  1. **Query, exhaustive** for `N = 2..10`: count `= F(N − 1) + N`; on every valid `t` and every coin vector,
     `q_1 = z` and `q_2 = z ⊕ e_t`; exhaustive single-gate `{0, 1, a, ¬a, b, ¬b}` replacement scan: no removable
     gate.
  2. **Decoder** `RDEC(M)` for every `M ≤ 1100` and `M ∈ {2047, 2048, 4095, 4096, 4097, 30517}`: count `= F(M)`
     and function on every valid input (this exercises every branch of `rdec`).
  3. **Query count at `10^9`**, built in full: `61,486`.
  4. **Reconstruction**: count `= 98,861`; bit-sliced over **all** `c ∈ [0, w − 1]` for 9 answer pairs, the output
     is `y_c`.
  5. **Preprocessing structure** at four instances: every preprocessing gate's inputs have disjoint non-empty
     supports, and no two gates compute the same (form, position).
  6. **Answer replacement scan** on real executions (§4.4) at the fourteen instances below, at positions `0` and
     `w − 1`.
  7. The compact closed forms used by `point()` (`composition`, `_counts`) agree with the explicit group lists
     (`group_sizes`, `table_bases`) at every listed point with `G < 10^5`; every listed composition has `G ≥ 2` and
     last group `≥ 2`; `W = w(2G − 1)`; and the σ-optimal compositions respect `S ≤ σ n0`.
- `{"mode": "answer_symbolic"}` (about 32 s), at fourteen instances `(n0; composition)`: `(2w+1; 1,2)`,
  `(3w; 1,2)`, `(3w+5; 2,2)`, `(4w−3; 2,2)`, `(5w+7; 2,2,2)`, `(3w+1; 1,3)`, `(4w+5; 2,3)`, `(4w+1; 1,4)`,
  `(5w+3; 1,2,3)`, `(5w; 1,2,2)`, `(3w+2; 1,1,2)`, `(5w+9; 3,1,2)`, `(6w−1; 2,1,1,2)` and `(4w+3; 1,2,2)`. These
  cover first groups of 1 to 4 blocks, last groups of 2 to 4 blocks, middle groups of size 1, a first group larger
  than the later ones, compositions outside `C(g, a)`, `G ∈ {2, 3, 4}`, `r = w` and `r < w`. At each:
  - the preprocessing circuit is built and its gate count checked `= G_P`;
  - its `T w` outputs are evaluated symbolically as linear forms in the database bits, each tagged with its
    position (every gate is asserted to combine wires of the same position), and every stored bit (block `b`,
    position `p`) is checked to be exactly the form of `T_k[o]` at position `p`;
  - the answer circuit **with its read nodes** is evaluated symbolically over these stored forms on **every**
    query vector; addresses are checked to be query-determined and in range, the counts `G_A` and `R = G` are
    checked, and the number of distinct blocks per execution is checked `≤ G`;
  - for **every** `t` and **every** `z`, `a(z) ⊕ a(z ⊕ e_t)` is checked to be exactly `x_t[p]` at all `w`
    positions. This proves correctness for **all** databases at these sizes.

The challenge's shipped scanner `checkers/odc_scan.py` (`scan_circuit_odc`, an exact single-gate output-level
scan) was run locally on the query circuit (the same procedure as in my telescoping-XOR submission) for every
`N = 2..64` with `max_exact_vectors = 6·10^7`, in default and `full=True` modes: 0 findings.

## 5. The cost theorem

Collecting §4, each server has `S_j = T w`, `R_j = B_j = G`, `U_j = G w`, `G_A,j = (G − 1) w`,
`G_P,j = w (T − 1 − g_0) − 2^{g_{G−1} − 1}(w − r)`, `C_q,j = N` and `C_a,j = w`. The client has `G_Q = F(N − 1) + N` and
`G_R = 98,861`. Both servers are identical, so

    W = w G + w (G − 1) = w (2G − 1),   S = T w,   C = N + w,   L = F(N − 1) + N + 98,861,   P = T w + G_P,j.

These are exact for every `n0 > 2w` and every composition with `G ≥ 2` and last group `≥ 2`, with perfect correctness and privacy. `costs.py` evaluates
exactly these expressions for any composition (`costs_of_runs`, `F`, `GQ_formula`, `GR_formula`).

**No padding (rules §5).**
1. No stored bit is unused on every execution (§4.4).
2. Every query bit is used, as an offset bit of a read. Query bits are independent coins or `z_u ⊕ [t = u]`, never
   equal to each other on every execution. Answer bits are used and pairwise different (§4.4).
3. No removable gate or read (§4.1–4.5).
4. No static duplicate read (§4.4).
5. No error-only subcircuit.

## 6. Native points

`costs.py` lists, for every `n0 = 10^k` (`k = 9..24`), the uniform compositions `C(g, 0)` for `g = 2, …, 9`, and the
compositions `C(g, a)` that minimise `W` subject to `S ≤ σ n0` for `σ = 2, 4, 16, 64` (`sigma_optimal`: for each
`g`, the largest feasible `a` found by bisection, since `S` grows and `W` falls with `a`). At `10^9`:

| `g` | `a` | `G` | `W` | `S` (`/n`) | `P` |
|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 15,259 | 999,981,056 | 1,500,053,504 (1.500) | 2,999,981,056 |
| 3 | 0 | 10,173 | 666,664,960 | 2,333,343,744 (2.333) | 4,666,533,888 |
| 4 | 0 | 7,630 | 500,006,912 | 3,749,937,152 (3.750) | 7,499,665,408 |
| 6 | 0 | 5,087 | 333,348,864 | 10,499,588,096 (10.50) | 20,998,635,520 |
| 9 | 0 | 3,391 | 222,199,808 | 56,772,067,328 (56.77) | 113,540,300,800 |
| 2 | 6,103 | 12,208 | 800,030,720 | 1,999,994,880 (2.000) | 3,999,868,928 |
| 4 | 622 | 7,474 | 489,783,296 | 3,999,760,384 (4.000) | 7,999,135,744 |
| 6 | 3,137 | 4,564 | 299,073,536 | 15,998,812,160 (16.00) | 31,996,608,512 |
| 9 | 484 | 3,338 | 218,726,400 | 63,996,461,056 (64.00) | 127,985,778,688 |

All have `C = 63,286` and `L = 160,347`. In general `W ≈ 2n/g` and `S ≈ (2^g − 1) n / g` for uniform `g`. No
direct sums are nominated. The scored headline is `C(2, 6103)` at `10^9` (the row with `a = 6,103`).

## 7. Relation to published work, and what is new

- **Source.** The skeleton is the two-server XOR scheme of Chor, Goldreich, Kushilevitz and Sudan (FOCS 1995 /
  J. ACM 1998). Precomputing all subset XORs of small groups, so that a group's contribution is one table lookup,
  is the "method of four Russians" (Arlazarov, Dinic, Kronrod, Faradzev, 1970) applied to the servers' inner
  products. This is in the spirit of PIR with preprocessing (Beimel, Ishai, Malkin, CRYPTO 2000 /
  J. Cryptology 2004).
- **What is new here.**
  - *Chaining.* Each table is shifted by the prefix XOR `P_k` (affine tables, allowed because each server reads
    exactly one entry per table, so the shifts cancel between the two servers). Then the last entry of table `k`
    equals the first entry of table `k + 1`, and consecutive tables share a block. This saves one block per group:
    `S ≈ 1.5 n` instead of `2 n` at `g = 2`.
  - *Offset = query bits.* The group's `g` query bits are used directly as the read offset, so no address gates
    are needed.
  - Exact circuits and counts for all `g ≥ 2` and `n0 > g w`.
  - The client circuits (range decoder, 2-level selector) are those of my telescoping-XOR construction.
  - With `g = 1` the chained layout degenerates to prefix-XOR storage, which is the telescoping idea.
- **Regime.** Storage `1.5n` to `57n`, server work `≈ 2n/g`, and the small communication `N + w ≈ 2√(n)·1.0` and
  client work `≈ 2n/w + 3w` of the block XOR scheme.
