# XOR-table two-server PIR: group subset-XOR tables, `W ≈ 2n/g` within storage `≈ (2^g/g)·n`

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the circuits
> described. `costs.py` evaluates the cost theorem (§5), builds the query, preprocessing, answer and
> reconstruction circuits with the procedures of §4, and checks counts and functions on small cases (§4.6). It
> lists native points `n0 = 10^k` (`k = 9..24`) for `g = 2..9`; the scored point is `n0 = 10^9`, `g = 3`
> (`S ≤ 2.667n`).

Notation. `w = 32768 = 2^15`. `bitlen(M)` is the number of binary digits of `M ≥ 1`. `[a, b]` is an integer
interval, `⊕` XOR, `e_t` a unit vector, `popcount(o)` the number of 1 bits of `o`. A *literal* is a wire or its
negation; negations of internal wires are absorbed into the truth table of the consuming two-input gate, so **no
circuit below contains a standalone NOT gate**.

## 0. The theorem

**Theorem.** Let `g ≥ 2` and `n0 > g·w` be integers. Put

    N = ⌈n0 / w⌉,   r = n0 − (N − 1)·w ∈ [1, w],   G = ⌊(N − 1) / g⌋ ≥ 1,   h = N − g·G ∈ [1, g].

There is a two-server PIR scheme for databases of `n0` bits with **perfect correctness** and **perfect privacy**
(`ε_c = ε_p = 0`) whose circuits have, for each server `j ∈ {1, 2}` (both identical),

| Quantity | Value |
|---|---|
| `S_j` | `2^g·G·w + (h − 1)·w + r` |
| `R_j` | `G + h` |
| `B_j` | `G + h` |
| `U_j` | `G·w + (h − 1)·w + r` (exact worst case) |
| `G_A,j` | `w·(G + 2h − 3) + 2r` |
| `G_P,j` | `G·w·(2^g − g − 1)` |
| `C_q,j`, `C_a,j` | `N`, `w` |

and, for the client, `G_Q = F(N − 1) + N` and `G_R = 98,861`, where `F` is the exact recursion

    F(1) = 0,   F(2) = 1,
    F(M) = F(2^κ − 1) + F(⌊M / 2^κ⌋) + (M + 1) − [M mod 2^κ = 0]   for M ≥ 3,  κ = ⌊bitlen(M)/2⌋

(the gate count of the range decoder of §4.1; `F(255) = 304`). Hence

    W = w·(2G + 3h − 3) + 2r,   S = 2^g G w + (h − 1) w + r,   C = N + w,
    L = F(N − 1) + N + 98,861,   P = S + G·w·(2^g − g − 1).

**Range.** Every integer pair `g ≥ 2`, `n0 > g·w`; no other side condition.

**Scored instance `n0 = 10^9`, `g = 3`.** `N = 30,518`, `r = 18,944`, `G = 10,172`, `h = 2`, `F(30,517) = 30,968`:

| | `S` | `R = B` | `U` | `G_A` | `G_P` | `C_q` | `C_a` | `G_Q` | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| each server | 2,666,580,480 | 10,174 | 333,367,808 | 333,386,752 | 1,333,264,384 | 30,518 | 32,768 | | |
| client | | | | | | | | 61,486 | 98,861 |

    W = 666,768,384    S = 2,666,580,480    C = 63,286    L = 160,347    P = 3,999,844,864.

Here `S = 2^3·10,172·w + (2 − 1)·w + 18,944`, `G_A = w·(10,172 + 2·2 − 3) + 2·18,944` and `G_P = 10,172·w·(2^3 − 3 − 1)`. The
board serves `n = 10^9` with this point unchanged (padding conversion, rules §5.1, `n0 = n`). `S ≤ 4n`, so the
point lies within the storage budgets `σ = 4, 16, 64`.

## 1. The scheme

**Index.** `i ∈ [0, n0 − 1]` on `ℓ = ⌈log₂ n0⌉ = 15 + bitlen(N − 1)` wires (as `n0 − 1 = (N−1)w + (r − 1)`,
`N ≥ 3`). The low 15 wires are the copy number `c = i mod w`, the others the data-block number
`t = ⌊i/w⌋ ∈ [0, N − 1]`; both wiring. The client keeps `c` (wiring to the reconstruction circuit); the query
circuit uses only `t`.

**Data blocks.** `x_u` (`u ∈ [0, N − 1]`) is the `w`-bit string of database bits `u w, …, u w + w − 1`, where
bits at positions `≥ n0` are 0 (only `x_{N−1}` has such positions, `p ≥ r`). Data blocks `g k, …, g k + g − 1`
form **group** `k ∈ [0, G − 1]`; data blocks `g G, …, N − 1` (`h` of them, including the last) are the **tail**.

**Layout of `DS_j` (both servers identical).** For each group `k` and each `o ∈ [0, 2^g − 1]`, storage block
`2^g·k + o` holds the table entry

    T_k[o] = ⊕_{j : bit j of o is 1} x_{g k + j}       (T_k[0] = 0, written as w zero bits).

After the `2^g G` table blocks, storage block `2^g G + j` (`j ∈ [0, h − 1]`) holds the tail data block
`x_{gG + j}`; the last of them, `x_{N−1}`, is stored with its `r` real bits only, so
`S_j = 2^g G w + (h − 1) w + r` and `⌈S_j / w⌉ = 2^g G + h`. Positions of the last storage block at or beyond
`S_j` read as constant zeros (rules §3), which agrees with `x_{N−1}[p] = 0` for `p ≥ r`.

**Preprocessing.** Compute and store the tables and tail (§4.3): entries with `popcount(o) ≥ 2` cost `w` XOR
gates each; `G_P,j = G·w·(2^g − g − 1)`, `P_j = S_j + G_P,j`.

**Query.** The client draws `N` fair coins `z` and sends `q_1 = z`, `q_2 = z ⊕ e_t` (each `N` bits).

**Answer (server `j`, query `q`).** For each group `k`, read node `ρ_k` has constant base `2^g·k` and offset the
`g` query wires `(q_{gk}, q_{gk+1}, …, q_{gk+g−1})` (an unsigned `g`-bit number, least significant first), so it
reads `T_k[o_k]` with `o_k = Σ_j q_{gk+j} 2^j`; the address lies in `[2^g k, 2^g k + 2^g − 1]`. For each tail
block `j`, read node `τ_j` has the constant address `2^g G + j` (a read at a constant address, rules §3). The
answer is

    a = ⊕_{k < G} ρ_k  ⊕  ⊕_{j < h} (q_{gG + j} ∧ τ_j)          (bitwise; positions p ≥ r of τ_{h−1} omitted).

**Reconstruction.** `y = a^{(1)} ⊕ a^{(2)}` and output `y_c` (§4.5).

## 2. Correctness

`T_k[o] ⊕ T_k[o'] = T_k[o ⊕ o']` (the entries are linear in `o`). For a group `k` not containing `t`, both servers
have the same `o_k` and the reads cancel; tail terms with `u ≠ t` cancel likewise (same query bit, same block). If
`t = g k + j` is in group `k`, the two offsets differ exactly in bit `j`, so the pair of reads contributes
`T_k[e_j] = x_t`. If `t` is a tail block, exactly one server has `q_t = 1` and the pair contributes `x_t` (for
`t = N − 1` at positions `p < r`; positions `p ≥ r` contribute `0 = x_{N−1}[p]` on both servers). Hence
`a^{(1)} ⊕ a^{(2)} = x_t` at every position, and `y_c = x_t[c] = x_{t w + c} = x_i` (for `t = N − 1`, validity of
`i` gives `c < r`). This holds for every database, index and coin vector: `ε_c = 0`.

## 3. Privacy

Servers use no coins; server `j`'s view is `DS_j` (a function of `x`) and `q_j`, of which the reads and the answer
are deterministic functions. `q_1 = z` is uniform, and `z ↦ z ⊕ e_t` is a bijection, so `q_2` is uniform for every
`t`. Each server's view has the same distribution for every two indices: `ε_p = 0`.

## 4. Circuits and exact counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free. No circuit
below contains a gate with a constant input or two equal inputs, or a standalone NOT; distinct gates have distinct
(truth table, input pair), so no two merge; every gate feeds an output.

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

Inputs: the `bitlen(N − 1)` wires of `t ∈ [0, N − 1]` and the `N` coins. `q_1 = z` is wiring. `RDEC(N − 1)`
computes `d_u = [t = u]` (`F(N − 1)` gates), and `q_{2,u} = z_u ⊕ d_u` is one XOR (or XNOR, when `d_u` is a
negated literal, e.g. `N = 2`) per `u ∈ [0, N − 1]`: `N` gates. Total `G_Q = F(N − 1) + N`.

*No removable gate.* An output gate `z_u ⊕ d_u` differs from `0`, `1`, `z_u`, `¬z_u` (vary `t` with `z_u` fixed)
and from `d_u`, `¬d_u` (vary `z_u`). It is the only wire other than the coin `z_u` itself that depends on `z_u`
(coins enter no other gate), so it equals no other existing wire or its negation. A decoder gate: by Lemma 2 its
replacement changes some `d_u` at some valid `t`, hence the output `q_{2,u}` for every `z`; by Lemma 2b it equals
no other wire. Every decoder output `d_u` feeds `q_{2,u}`, so every gate feeds an output.

### 4.3 Preprocessing: `G_P,j = G·w·(2^g − g − 1)`

For each group `k`, position `p ∈ [0, w − 1]` and `o` in increasing order: `T_k[0][p] = 0` (a constant output,
written); if `popcount(o) = 1`, `o = 2^j`, then `T_k[o][p] = x_{gk+j}[p]` (wiring); if `popcount(o) ≥ 2`, with
`j = bitlen(o) − 1` its top bit, `T_k[o][p] = T_k[o − 2^j][p] ⊕ x_{gk+j}[p]` (one XOR). Groups never contain the
last data block (`g G ≤ N − 1`), so every `x_{gk+j}[p]` is a database input. That is `2^g − g − 1` XORs per
group and position: `G·w·(2^g − g − 1)` gates. The tail blocks are wiring. Each XOR output is a stored bit (an
output), its two inputs are XOR-linear forms with disjoint non-empty supports (`T_k[o − 2^j]` involves blocks
`gk + j'` with `j' < j`), so it differs from `0, 1`, either input and either negation on some database; and the
forms of distinct gates are distinct (distinct `(k, o, p)` give distinct supports), so no gate equals another
existing wire or its negation. No two stored bits are equal on every execution except the constant-zero entries
`T_k[0]`, which are table entries read and used (below), not copies of other stored bits.

### 4.4 Answer: `G_A,j = w·(G + 2h − 3) + 2r`, `R_j = B_j = G + h`, `U_j = G w + (h − 1) w + r`

- *Reads.* `G` table reads (offset `g` query wires, base `2^g k`) and `h` tail reads (constant addresses): `G + h`
  read nodes. Table read `k` addresses a block in `[2^g k, 2^g k + 2^g − 1]` and tail read `j` the block
  `2^g G + j`, all inside `[0, ⌈S_j/w⌉ − 1] = [0, 2^g G + h − 1]`; the ranges are disjoint, so the `G + h` read
  blocks are always distinct: `B_j = G + h` (exact).
- *Gates.* Per position `p`: `h` tail ANDs `q_u ∧ τ_j[p]` for `p < r`, and `h − 1` for `p ≥ r` (the last tail block
  is beyond `S_j` there); then a left-to-right XOR chain of the `G + h` terms (`G + h − 1` for `p ≥ r`):
  `G + h − 1` (resp. `G + h − 2`) XORs. Total ANDs `(h − 1) w + r`; XORs
  `r (G + h − 1) + (w − r)(G + h − 2) = w (G + h − 2) + r`; sum `w (G + 2h − 3) + 2r`. (Example `g = 2`,
  `n0 = 2w + 1`: `N = 3`, `G = 1`, `h = 1`, `r = 1`: one table read, one tail read, position 0 has one AND and one
  XOR, the other positions none: `G_A = 2 = w·0 + 2`; `R = 2`.)
- *Used bits (`U_j`, rules §4.1: distinct positions below `S_j` among read-node output wires that feed a gate,
  worst case over one execution).* In every execution the `G` table reads fetch `G` distinct blocks, and every wire
  of each feeds the XOR chain (`G + h ≥ 2`): `G w` positions. The `h` tail reads fetch the tail blocks, whose wires
  feed the ANDs at all positions below `S_j`: `(h − 1) w + r` positions (positions `≥ r` of the last tail block
  are beyond `S_j` and are not wired). So every execution uses exactly `G w + (h − 1) w + r` stored positions:
  `U_j = G w + (h − 1) w + r` (exact). At the scored instance (`10^9`, `g = 3`): `333,367,808`. Over all executions every stored bit is used
  (each table entry is read when `o_k` equals its index, and every `o_k` occurs because queries range over
  `{0,1}^N`; this includes the zero entries `T_k[0]`, read when `o_k = 0`). So no stored bit is unused on every
  execution (rules §5, kind 1).

*No removable gate or read.* For a fixed query every answer wire is an XOR-linear form in the stored bits; at the
query `q` with `o_k = 2^0` for all `k` and all tail bits 1, the chain gate after `m` terms at position `p` has the
form "position `p` of the first `m` read blocks", and the AND `q_u ∧ τ_j[p]` is position `p` of tail block `j`.
- AND `q_u ∧ τ_j[p]`: `(q_u, x) = (1,1), (1,0), (0,1), (0,0)` separate it from `0`/`¬q_u`/`¬x`, `1`/`q_u`/`¬x`,
  `x`/`¬q_u`, `¬x` respectively; the change reaches `a_p` through XORs.
- Chain XOR `s ⊕ v`: at the query above, `s` and `v` are forms on disjoint sets of stored bits (different blocks),
  so they take all four value pairs, separating the gate from `0, 1, s, ¬s, v, ¬v`; the change reaches `a_p`.
- *Other existing wires.* The forms above are pairwise distinct across gates and distinct from single read wires,
  query wires and constants; a gate's form is never the complement of another's (different supports). So no gate
  equals another existing wire or its negation on every execution.
- Reads: every read feeds gates; no two read nodes ever address the same block (disjoint ranges): no static
  duplicate read.
- No answer bit is ignored by the client (`a_p` is used when `c = p`), and no two answer bits are equal on every
  execution (different positions).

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
`build_selector`, `build_reconstruct` (pseudocode = §4.1–4.5; one code path at every parameter), with a gate
builder that absorbs negations into truth tables and merges identical gates, and counts the gates (and read
nodes) reachable from the outputs.

- `{"mode": "small_case_test"}` (about 11 s; both modes stay below 300 MB of memory):
  1. **Query, exhaustive** for `N = 2..10`: count `= F(N − 1) + N`; on every valid `t` and every coin vector,
     `q_1 = z`, `q_2 = z ⊕ e_t`; exhaustive single-gate `{0, 1, a, ¬a, b, ¬b}` replacement scan: no removable gate.
  2. **Decoder** `RDEC(M)` for every `M ≤ 1100` and `M ∈ {2047, 2048, 4095, 4096, 4097, 30517}`: count `= F(M)`,
     function on every valid input (all branches of `rdec` used at the listed points).
  3. **Query count at `10^9` and `10^10`** (built in full): `61,486` and `611,609`.
  4. **Reconstruction**: count `= 98,861`; bit-sliced over **all** `c ∈ [0, w − 1]` for 9 answer pairs, output `y_c`.
  5. **Preprocessing structure**: every preprocessing gate's inputs are non-empty linear forms (tagged with their
     position) with disjoint supports, and no two gates compute the same (form, position).
  6. **Answer replacement scan on real executions**: at eight instances, for positions `0` and `w − 1`, each gate
     in the cone of `a_p` is replaced by `0`, `1`, and every non-descendant existing wire (query wires, read wires,
     other gates) and its negation. The scan runs over every query and every database supported on position `p`
     (stored values given by the layout), and the output changes for every replacement.
  7. The closed forms used by `point()` agree with `W = w (2G + 3h − 3) + 2r` and
     `U = w (G + h − 1) + r ≤ S` at all listed points.
- `{"mode": "answer_symbolic"}` (about 14 s), at `(n0, g) ∈ {(2w+1, 2), (3w, 2), (3w+5, 2), (4w−3, 2), (5w+7, 2),
  (3w+1, 3), (4w+5, 3), (5w−1, 3)}` (covering `G ∈ {1, 2}`, `h ∈ {1, 2}` including `h = g`, `r = w` and `r < w`):
  - the preprocessing circuit is built and its gate count checked `= G_P`;
  - its `S_j` outputs are evaluated symbolically as linear forms in the database bits, each tagged with its
    position (every gate is asserted to combine wires of the same position), and every stored bit is checked to be
    exactly `T_k[o]`, or the tail block, at that position;
  - the answer circuit **with its read nodes** is evaluated symbolically over these stored forms on **every**
    query vector (`2^N`); addresses are checked to be query-determined and in range, the counts `G_A` and
    `R = G + h` are checked, and there are exactly `G + h` distinct blocks per execution;
  - for **every** `t` and **every** `z`, `a(z) ⊕ a(z ⊕ e_t)` is checked to be exactly `x_t[p]` at all `w`
    positions. This proves correctness for **all** databases at these sizes.

The challenge's shipped scanner `checkers/odc_scan.py` (`scan_circuit_odc`, exact single-gate output-level scan)
was run locally on the query circuit (identical to the telescoping-XOR submission's) for every `N = 2..64` with
`max_exact_vectors = 6·10^7`, in default and `full=True` modes: 0 findings.

## 5. The cost theorem

Collecting §4, each server has `S_j = 2^g G w + (h − 1) w + r`, `R_j = B_j = G + h`, `U_j = G w + (h − 1) w + r`,
`G_A,j = w (G + 2h − 3) + 2r`, `G_P,j = G w (2^g − g − 1)`, `C_q,j = N`, `C_a,j = w`; the client has
`G_Q = F(N − 1) + N` and `G_R = 98,861`. Both servers are identical, so

    W = w (G + h) + w (G + 2h − 3) + 2r = w (2G + 3h − 3) + 2r,   S = S_j,   C = N + w,
    L = F(N − 1) + N + 98,861,   P = S_j + G w (2^g − g − 1),

exact for every `g ≥ 2`, `n0 > g w`, with perfect correctness and privacy. `costs.py` evaluates exactly these
expressions (`point`, `F`, `S_formula`, `GA_formula`, `GP_formula`, `GQ_formula`, `GR_formula`).

**No padding (rules §5).** (1) No stored bit is unused on every execution (§4.4; the zero entries are table
entries, read whenever their group's offset is 0, and feed the XOR chain). (2) Every query bit is used (as an offset bit of
a table read or in a tail AND), query bits are independent coins or `z_u ⊕ [t = u]`, never equal to each other on
every execution; answer bits are used and pairwise different (§4.4). (3) No removable gate or read (§4.1–4.5).
(4) No static duplicate read (disjoint address ranges). (5) No error-only subcircuit.

## 6. Native points

`costs.py` lists `n0 = 10^k` (`k = 9..24`) for every `g = 2, …, 9` (128 points); at `10^9`:

| `g` | `G` | `h` | `W` | `S` (`/n`) | `P` |
|---:|---:|---:|---:|---:|---:|
| 2 | 15,258 | 2 | 1,000,084,480 | 1,999,948,288 (2.000) | 2,499,922,432 |
| 3 | 10,172 | 2 | 666,768,384 | 2,666,580,480 (2.667) | 3,999,844,864 |
| 4 | 7,629 | 2 | 500,110,336 | 3,999,844,864 (4.000) | 6,749,702,656 |
| 6 | 5,086 | 2 | 333,452,288 | 10,666,166,784 (10.67) | 20,165,675,520 |
| 9 | 3,390 | 8 | 222,893,056 | 56,875,010,560 (56.88) | 112,638,937,600 |

(all with `C = 63,286`, `L = 160,347`). No direct sums are nominated. The scored headline is `g = 3` at `10^9`.

## 7. Relation to published work, and what is new

- **Source.** The skeleton is the two-server XOR scheme of Chor, Goldreich, Kushilevitz and Sudan (FOCS 1995 /
  J. ACM 1998). Precomputing all subset-XORs of small groups so that a group's contribution is one table lookup is
  the classical "method of four Russians" (Arlazarov, Dinic, Kronrod, Faradzev, 1970) applied to the servers'
  inner products, in the spirit of preprocessing for PIR (Beimel, Ishai, Malkin, *Reducing the servers'
  computation in private information retrieval: PIR with preprocessing*, CRYPTO 2000 / J. Cryptology 2004).
- **What is new here.** The block-level instantiation in this cost model: the group's `g` query bits are used
  directly as the read offset into a `2^g`-block table (no address gates), so a server does one read and `w`
  XORs per `g` data blocks; a masked tail that keeps `S ≤ (2^g/g)·n0` exactly (in particular `S ≤ 2n` for
  `g = 2` at `n = 10^9`); and exact circuits and counts for all `g ≥ 2`, `n0 > g w` (the client is the range
  decoder and 2-level selector of the telescoping-XOR construction).
- **Regime.** Storage `2n` to `57n` with server work `≈ 2n/g` and the small communication `N + w ≈ 2√n` and client
  work `≈ 2n/w + 3w` of the XOR scheme.
