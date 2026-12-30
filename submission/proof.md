# Two-server cube PIR (CGKS, d = 3) with storage exactly n0: exact circuits and costs

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the circuits
> described. `costs.py` evaluates the cost theorem (§5), builds the query, answer and reconstruction circuits with
> the procedures of §4 and checks counts and functions on small cases (§4.6). It lists one native point per grid
> size `n0 = 10^k` (`k = 9..24`); the scored point is `n0 = 10^9` with `α = β = 10`.

Notation. `w = 32768` (one block). `bitlen(M)` is the number of binary digits of `M ≥ 1`. `[a, b]` is an
integer interval, `⊕` is XOR, `e_u` a unit vector. A *literal* is a wire or its negation; negations of internal
wires are always absorbed into the 4-bit truth table of the consuming two-input gate, so **no circuit below
contains a standalone NOT gate**.

## 0. The theorem

**Theorem.** Let `α, β ≥ 1` and `n0 > 2^{α+β}` be integers. Put

    d1 = 2^α,   d2 = 2^β,   d3 = ⌈n0 / 2^{α+β}⌉ ≥ 2,   D = d1 + d2 + d3,
    V = ⌈n0 / d1⌉ (number of rows),   N = ⌈n0 / w⌉ (number of blocks).

There is a two-server PIR scheme for databases of `n0` bits with **perfect correctness** and **perfect privacy**
(`ε_c = ε_p = 0`) whose circuits have, for each server `j ∈ {1, 2}` (both servers are identical),

| Quantity | Value |
|---|---|
| `S_j` | `n0` |
| `R_j` | `N` |
| `B_j` | `N` |
| `U_j` | `n0` |
| `G_A,j` | `4·n0 + 4·V − D` |
| `G_P,j` | `0` |
| `C_q,j`, `C_a,j` | `D`, `D` |

and, for the client,

    G_Q = F(d1 − 1) + F(d2 − 1) + F(d3 − 1) + D,
    G_R = D + RSEL(d1) + RSEL(d2) + RSEL(d3) + 2,

where `F` is the exact recursion

    F(1) = 0,   F(2) = 1,
    F(M) = F(2^κ − 1) + F(⌊M / 2^κ⌋) + (M + 1) − [M mod 2^κ = 0]   for M ≥ 3,  κ = ⌊bitlen(M) / 2⌋,

(the gate count of the range decoder of §4.1) and, for `d ≥ 2`, with `k = bitlen(d − 1)`, `λ = ⌈k / 2⌉` and
`G = ⌈d / 2^λ⌉`,

    RSEL(d) = 2d + 2G − 3 + F(2^λ − 1) − [d mod 2^λ = 1]

(the gate count of the range selector of §4.4). Hence

    W = w·N + 4·n0 + 4·V − D,   S = n0,   C = 2D,   L = G_Q + G_R,   P = n0.

**Range.** Every integer triple with `α ≥ 1`, `β ≥ 1`, `n0 > 2^{α+β}`; no other side condition (`n0 < w` is
allowed: then `N = 1` and the single block is partly beyond `S_j`).

**Scored instance `n0 = 10^9`, `α = β = 10`.** `d1 = d2 = 1024`, `d3 = 954`, `D = 3002`, `V = 976,563`,
`N = 30,518`; `F(1023) = 1120`, `F(953) = 1048`, `RSEL(1024) = 2157`, `RSEL(954) = 2013`:

| | `S` | `R = B` | `U` | `G_A` | `G_P` | `C_q` | `C_a` | `G_Q` | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| each server | 1,000,000,000 | 30,518 | 1,000,000,000 | 4,003,903,250 | 0 | 3,002 | 3,002 | | |
| client | | | | | | | | 6,290 | 9,331 |

    W = 5,003,917,074    S = 1,000,000,000    C = 6,004    L = 15,621    P = 1,000,000,000.

The board serves `n = 10^9` with this point unchanged (padding conversion, rules §5.1, `n0 = n`).

## 1. The scheme

**Index.** `i ∈ [0, n0 − 1]` arrives on `ℓ = ⌈log₂ n0⌉` wires. Since `n0 − 1 = 2^{α+β}(d3 − 1) + (e − 1)` with
`1 ≤ e ≤ 2^{α+β}` and `d3 ≥ 2`, `ℓ = α + β + bitlen(d3 − 1)`. The low `α` wires are `i1 = i mod d1`, the next `β`
wires `i2 = ⌊i / d1⌋ mod d2`, the remaining wires `i3 = ⌊i / (d1 d2)⌋ ∈ [0, d3 − 1]`: all wiring. So
`i = i1 + d1·i2 + d1 d2·i3`, and every `(a, b, c) ∈ [0,d1) × [0,d2) × [0,d3)` with `a + d1 b + d1 d2 c < n0` is a
valid index ("cell" `(a, b, c)`). Cells with `a + d1 b + d1 d2 c ≥ n0` do not exist (their bit is taken as 0).

**Layout (both servers identical).** `DS_j = x`: database bit `i` is stored at position `i`, so `S_j = n0`; block
`k` is positions `[k w, (k+1) w)` and the positions `≥ n0` of the last block read as constant zeros. Cell
`(a, b, c)` sits at position `a + d1·ρ` with **row index** `ρ = b + d2·c`; row `ρ ∈ [0, V − 1]` holds the
`len_ρ = min(d1, n0 − d1 ρ)` cells `a < len_ρ` (`len_ρ = d1` except possibly for the last row `ρ = V − 1`). Rows
`ρ ≥ V` hold no cell. Since `d1 d2 < n0`, slab `c = 0` is complete: every row `(b, 0)` is full, and every
`c ∈ [0, d3 − 1]` has row `(0, c)` (`d1 d2 c < n0`).

**Preprocessing.** Store `x`; no gates.

**Query.** The client draws `D` fair coins `z = (z^1, z^2, z^3) ∈ {0,1}^{d1} × {0,1}^{d2} × {0,1}^{d3}` and sends

    q_1 = (z^1, z^2, z^3),     q_2 = (z^1 ⊕ e_{i1}, z^2 ⊕ e_{i2}, z^3 ⊕ e_{i3}).

**Answer (server `j`, query `(s^1, s^2, s^3) = q_j`).** The server reads all `N` blocks (read node `k` at the
constant address `k`) and outputs `(P^1, P^2, P^3) ∈ {0,1}^{d1} × {0,1}^{d2} × {0,1}^{d3}`:

    P^1[a] = ⊕_{(b, c) : (a,b,c) exists} s^2_b s^3_c x_{abc},
    P^2[b] = ⊕_{(a, c) : (a,b,c) exists} s^1_a s^3_c x_{abc},
    P^3[c] = ⊕_{(a, b) : (a,b,c) exists} s^1_a s^2_b x_{abc},

computed by the circuit of §4.3.

**Client state.** The client keeps the `ℓ` index wires (wiring from the query side to the reconstruction circuit);
the coins are not needed for reconstruction.

**Reconstruction.** `y^m = P^m(q_1) ⊕ P^m(q_2)` for `m = 1, 2, 3` (`D` XORs), and output
`y^1[i1] ⊕ y^2[i2] ⊕ y^3[i3]` (three range selectors of §4.4 and 2 XORs).

## 2. Correctness

For sets `A, B, C` let `X(A, B, C) = ⊕_{(a,b,c) ∈ A×B×C, cell exists} x_{abc}`, and identify `s^m` with the set
`{u : s^m_u = 1}`. Write `S_m = z^m` (as sets) and `S_m' = S_m △ {i_m}`.

**Lemma A (eight-term identity).** `⊕_{σ ∈ {0,1}^3} X(S_1 △ σ_1{i1}, S_2 △ σ_2{i2}, S_3 △ σ_3{i3}) = x_i`.

*Proof.* A cell `(a, b, c)` is counted once for each `σ` with `a ∈ S_1 △ σ_1{i1}`, `b ∈ S_2 △ σ_2{i2}` and
`c ∈ S_3 △ σ_3{i3}`; the count factorises over the three coordinates. For coordinate 1: if `a ≠ i1`, membership
does not depend on `σ_1`, so the number of admissible `σ_1` is 0 or 2; if `a = i1`, exactly one `σ_1` is
admissible. So the total count is odd iff `(a, b, c) = (i1, i2, i3)`, a cell that exists because `i` is valid. ∎

**Lemma B (one coordinate flipped).** `X(A △ {u}, B, C) = X(A, B, C) ⊕ ⊕_{(b,c) ∈ B×C} x_{ubc}` and similarly for
the other coordinates (existing cells only). *Proof.* The two sides differ exactly in the cells with first
coordinate `u`. ∎

Server 1 has `(S_1, S_2, S_3)`; for `σ ∈ {000, 100, 010, 001}`, by Lemma B the four terms of Lemma A are
`X`, `X ⊕ P^1_{(1)}[i1]`, `X ⊕ P^2_{(1)}[i2]`, `X ⊕ P^3_{(1)}[i3]`, where `P^m_{(1)}` is server 1's answer
(`P^1[a] = ⊕_{(b,c) ∈ S_2 × S_3} x_{abc}`, etc.). Their XOR is `P^1_{(1)}[i1] ⊕ P^2_{(1)}[i2] ⊕ P^3_{(1)}[i3]`
(`X` occurs four times). Server 2 has `(S_1', S_2', S_3')`, which is `σ = 111`; the terms `σ ∈ {111, 011, 101,
110}` are one flip away from it and XOR to `P^1_{(2)}[i1] ⊕ P^2_{(2)}[i2] ⊕ P^3_{(2)}[i3]`. By Lemma A the XOR of
all eight terms is `x_i`, so

    y^1[i1] ⊕ y^2[i2] ⊕ y^3[i3] = x_i

for every database, index and coin vector: `ε_c = 0`. (Cells that do not exist contribute nothing on either side,
consistently with the circuit, which omits them.)

## 3. Privacy

Servers use no coins. Server `j`'s view is `x` (independent of `i`) and `q_j`, of which the reads and answer are
deterministic functions. `q_1 = z` is uniform on `{0,1}^D`; for every fixed `i`, `z ↦ z ⊕ (e_{i1}, e_{i2},
e_{i3})` is a bijection, so `q_2` is uniform too. Each server's view has the same distribution for every two
indices: `ε_p = 0`.

## 4. Circuits and exact counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free. No circuit
below has a constant input, two equal inputs or a standalone NOT; distinct gates have distinct (truth table, input
pair), so none merge; every gate feeds an output.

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

Mechanically, `costs.small_case_test()` (§4.6) checks `RDEC(M)` on its own: count `= F(M)` for every `M < 3000`
and every decoder size used at the listed points, function on every valid input for `M ≤ 1100` (this exercises
every branch of the construction, including the top row with `R = 0`), and an exhaustive replacement scan over all
valid inputs, observing all `M + 1` outputs, for `M ≤ 130`. The decoders inside the query circuits of the small
instances are additionally scanned as part of the query circuit wherever `n0·2^D ≤ 3·10^5` (§4.6).

### 4.2 Query: `G_Q = F(d1 − 1) + F(d2 − 1) + F(d3 − 1) + D`

Inputs: the `ℓ` index wires (fields `i1`, `i2`, `i3`, each on exactly `bitlen(d_m − 1)` wires: `α`, `β` and
`bitlen(d3 − 1)`; `i1` and `i2` take every value, `i3` takes every value in `[0, d3 − 1]`) and the `D` coins.
`q_1 = z` is wiring. Three decoders `RDEC(d1 − 1)`, `RDEC(d2 − 1)`, `RDEC(d3 − 1)` act on the three fields (disjoint
wires): `F(d1 − 1) + F(d2 − 1) + F(d3 − 1)` gates, outputs `[i_m = u]`. Then `q_2` coordinate `u` of block `m` is
`z^m_u ⊕ [i_m = u]`: one XOR/XNOR each, `D` gates.

*No removable gate.* An output gate `z^m_u ⊕ d` differs from `0, 1, z^m_u, ¬z^m_u` (vary `i_m`) and from `d, ¬d`
(vary `z^m_u`); it is the only gate depending on `z^m_u`, so it equals no other wire or negation. A decoder gate:
by Lemma 2 of §4.1 a replacement changes some decoder output at some valid field value, hence the corresponding
`q_2` output for every `z`; by Lemma 2b it equals no other wire of its decoder, and wires of different decoders
depend on disjoint index fields (each field takes every value in its range independently of the other two
fields, because `d1 d2 < n0` makes the triples `(i1, i2, 0)` and `(0, 0, i3)` valid), so they never coincide
except through constants, which Lemma 2b excludes.

### 4.3 Answer: `G_A,j = 4 n0 + 4V − D`, `R_j = B_j = N`, `U_j = n0`

*Reads.* `N` read nodes at the constant addresses `0, …, N − 1` (empty offsets; reads at constant addresses in
the sense of rules §3), each a distinct block: `R_j = B_j = N`. Cell `(a, b, c)`'s bit is output wire
`(a + d1 ρ) mod w` of read node `⌊(a + d1 ρ)/w⌋` (wiring); we write `x_{a,ρ}` for it. Read wires of positions
`≥ n0` are not used.

*Gates.* The circuit is, with every "chain" a left-to-right XOR of its terms
(a chain of `m ≥ 1` terms has `m − 1` XORs, and its first term is used directly):

1. Row sums: for each row `ρ = b + d2 c < V`: `U_ρ = ⊕_{a < len_ρ} (s^1_a ∧ x_{a,ρ})` — `len_ρ` ANDs and
   `len_ρ − 1` XORs. Total `Σ_ρ (2 len_ρ − 1) = 2 n0 − V`.
2. `P^2[b] = ⊕_{c : b + d2 c < V} (s^3_c ∧ U_{b + d2 c})` for each `b`; each `b` has at least one row (`c = 0`).
   Total `Σ_b (2 t_b − 1) = 2V − d2`, where `t_b` is the number of rows with that `b` (`Σ_b t_b = V`).
3. `P^3[c] = ⊕_{b : b + d2 c < V} (s^2_b ∧ U_{b + d2 c})` for each `c`; each `c` has at least one row (`b = 0`).
   Total `2V − d3`.
4. Row masks `m_ρ = s^2_b ∧ s^3_c` for each row `ρ = b + d2 c < V`: `V` gates.
5. `P^1[a] = ⊕_{ρ < V : a < len_ρ} (m_ρ ∧ x_{a,ρ})` for each `a`; each `a` has at least one row (`ρ = 0`).
   Total `Σ_a (2 t_a − 1) = 2 n0 − d1` (`Σ_a t_a = n0`).

Sum: `(2 n0 − V) + (2V − d2) + (2V − d3) + V + (2 n0 − d1) = 4 n0 + 4V − D`. The outputs are
`(P^1, P^2, P^3)`, `C_a,j = D`; they equal the formulas of §1 because `s^3_c ∧ U_ρ = ⊕_a s^1_a s^3_c x_{a,ρ}`
etc. Example (`n0 = 9`, `α = β = 1`: `d = (2, 2, 3)`, `V = 5`, rows `0..3` full, row 4 has one cell): rows
`13 = 2·9 − 5`, `P^2` `8 = 2·5 − 2` (`b = 0`: rows 0, 2, 4; `b = 1`: rows 1, 3), `P^3` `7 = 2·5 − 3`, masks `5`,
`P^1` `16 = 2·9 − 2`: total `49 = 4·9 + 4·5 − 7`.

*Used bits.* Every stored position `< n0` is a cell bit and feeds the AND `s^1_a ∧ x_{a,ρ}` (and
`m_ρ ∧ x_{a,ρ}`): `U_j = n0 = S_j`.

*No removable gate.* All inputs (`s^1, s^2, s^3` — every vector occurs as a query — and the database bits) are
free, so it suffices to exhibit executions.
- An AND `τ = s ∧ v` (`s` a query bit or `m_ρ`, `v` a database bit or `U_ρ`): `(s, v) = (1, 1)` separates it
  from `0`, `¬s`, `¬v`; `(1, 0)` from `1`, `s`, `¬v`; `(0, 1)` from `v`, `¬s`; `(0, 0)` from `¬v`. The values
  of `s` and `v` can be set independently (`v` depends on database bits that `s` does not; `U_ρ` takes both
  values for `s^1 = e_0` by choosing `x_{0,ρ}`). A change of `τ` reaches an output: through the XOR chain of its
  output (`P^1`, `P^2`, `P^3`), and for terms of a row sum `U_ρ` through `s^3_c ∧ U_ρ` into `P^2[b]` with
  `s^3_c = 1`.
- A mask `m_ρ = s^2_b ∧ s^3_c`: same table argument with free `s^2_b, s^3_c`; observable through
  `m_ρ ∧ x_{0,ρ}` in `P^1[0]` with `x_{0,ρ} = 1` (all other database bits 0).
- A chain XOR `g = u ⊕ τ` (`u` the earlier part of the chain): with all other terms 0, `(u, τ)` takes all four
  values by choosing the two disjoint groups of database bits (or query bits), which separates `g` from
  `0, 1, u, ¬u, τ, ¬τ`; the difference reaches the output through the rest of the chain.
- *Other existing wires.* For a fixed query every gate is either a query-only bit (`m_ρ`) or an XOR-linear form
  in the database bits. Take the all-ones query: the forms are `{(a, ρ)}` for row/`P^1` terms, the prefix sets of
  row `ρ` for row-chain gates, full rows `ρ` for `P^2`/`P^3` terms, unions of full rows `(b, c' ≤ c)` resp.
  `(b' ≤ b, c)` for `P^2`/`P^3` chain gates, and unions over rows of single columns `a` for `P^1` chain gates.
  These are pairwise distinct except for: (i) the triple (`P^2` term of row `ρ`, `P^3` term of row `ρ`, row sum
  `U_ρ`), all with form "row `ρ`", which a query with `s^3_c = 0` (the `P^2` term becomes 0, `U_ρ` and the `P^3`
  term do not) resp. `s^2_b = 0` separates; (ii) the row-sum AND `s^1_a ∧ x_{a,ρ}` and the `P^1` AND
  `m_ρ ∧ x_{a,ρ}`, both with form `{(a, ρ)}`, separated by `s^1_a = 0`, `s^2_b = s^3_c = 1`; (iii) for a last row
  with a single cell (`len_{V−1} = 1`), `U_{V−1}` is the AND `s^1_0 ∧ x_{0,V−1}` itself, whose form `{(0, V−1)}`
  also equals those of the `P^1`, `P^2` and `P^3` terms of that row; these are separated by `s^1_0 = 0` (the row
  sum and the `P^2`, `P^3` terms vanish, the `P^1` term does not) and by `s^1_0 = 1` with `s^2_b = 0` resp.
  `s^3_c = 0`; (iv) an AND term and the first element of its chain, which are the same wire. A non-empty linear form never equals a query-only bit, a constant or the
  negation of another form; distinct masks `m_ρ` are distinct products. So no gate equals another existing wire
  or its negation on every execution.
- No answer bit is ignored by the client (`P^m[u]` is used when `i_m = u`) and no two answer bits are equal on
  every execution (different supports at the all-ones query).

`costs.py` (mode `answer_symbolic`) evaluates the answer circuit symbolically on every query at 21 small
instances and checks that every output's linear form is exactly the set in §1, and it runs an exhaustive
replacement scan over every query and every database for the smallest ones (§4.6).

### 4.4 The range selector `RSEL(d)`: `2d + 2G − 3 + F(2^λ − 1) − [d mod 2^λ = 1]` gates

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

`costs.py` checks the count for every `d ≤ 1100`, the function on every `v` for `y = 0` and every unit vector `y`
for `d ≤ 300` and `d ∈ {954, 1024}`, and an exhaustive replacement scan over every `y ∈ {0,1}^d` and every valid `v`
for `d ≤ 12` (covering `G = 1`, odd list lengths in the mux tree, and `e = 1`: `d = 5, 9`).

### 4.5 Reconstruction: `G_R = D + RSEL(d1) + RSEL(d2) + RSEL(d3) + 2`

`y^m_u = P^m_{(1)}[u] ⊕ P^m_{(2)}[u]`: `D` XORs. `o_m = RSEL(d_m)(y^m, i_m)` on the field wires of `i_m`
(`k = bitlen(d_m − 1)` wires as required). Output `(o_1 ⊕ o_2) ⊕ o_3`: 2 XORs. Every field takes every value of its
range on valid indices (§4.2), so each selector is used on its full valid domain.

*No removable gate — over real executions only.* The reconstruction's inputs are the two answers actually produced
by the servers (and the index), so the separating executions must be protocol executions `(x, i, z)`. Three
families suffice (`S_m = z^m`, `S_m' = S_m △ {i_m}`; slab `c = 0` is complete, so every `i = (a, 0, 0)`,
`(0, b, 0)`, `(0, 0, c)` is valid and every cell `(a, b, 0)` exists):
- *Selector families:* `i = (v, 0, 0)`, `z^1 = e_v`, `z^2 = z^3 = 0`. Then `S_1' = ∅` and `S_2' = S_3' = {0}`, so
  `y^1[a] = x_{a,0,0}` for every `a` (row 0 is full) and `y^2 = y^3 = 0`. Hence selector 1 sees an arbitrary
  `(v, y^1) ∈ [0, d1 − 1] × {0,1}^{d1}` with `o_2 = o_3 = 0`, which is exactly what the §4.4 arguments use, and a
  change of its output flips the final output. Symmetrically for selector 2 (`i = (0, v, 0)`, `z^2 = e_v`,
  `z^1 = z^3 = 0`: `y^2[b] = x_{0,b,0}`, `y^1 = y^3 = 0`) and selector 3 (`i = (0, 0, v)`, `z^3 = e_v`,
  `z^1 = z^2 = 0`: `y^3[c] = x_{0,0,c}`, which exists for every `c`).
- *Pre-selector XORs* `y^1_u = P^1_{(1)}[u] ⊕ P^1_{(2)}[u]`, with `i = (u, 0, 0)`: `z^2 = z^3 = e_0`
  (`S_2' = S_3' = ∅`) gives `(P_{(1)}, P_{(2)}) = (x_{u,0,0}, 0)`; `z^2 = z^3 = 0` gives `(0, x_{u,0,0})`; and
  `x = 0` gives `(0, 0)`. These three input pairs separate an XOR from `0, 1, a, ¬a, b, ¬b`. The changed `y^1_u` is
  selected (`i1 = u`) and flips the output. The same holds for `y^2` and `y^3`.
- *Final XORs* `t = o_1 ⊕ o_2` and `out = t ⊕ o_3`: take `i = (i1, 0, 0)` with `i1 ∈ {0, 1}`, `a' = 1 − i1`,
  `z^1 = e_{i1} ⊕ e_{a'}` and `z^2 = z^3 = 0`. Then `S_1' = {a'}`, so `o_1 = x_{i1,0,0} = p` and
  `o_2 = o_3 = x_{a',0,0} = q`. `(o_1, o_2) = (p, q)` and `(t, o_3) = (p ⊕ q, q)` take all four values.
- *Other wires:* in these families every wire is a single database bit, 0, a function of `i` (decoder wires), or
  (for `t` only) `p ⊕ q`. A gate's map is distinct from every other wire's and from its negation (as in §4.4).

`costs.py` (`test_reconstruct_real`) runs the function check and the single-gate replacement scan over real
executions only: exhaustively over every `(x, i, z)` for the smallest instances, and on 20,000 random executions
for the others. A sampled scan that finds every gate necessary is conclusive, because all its executions are
valid.

At `10^9`: `3002 + 2157 + 2157 + 2013 + 2 = 9331`.

### 4.6 Cost script and small-case tests (rules §8.5)

`costs.py` builds every circuit with the procedures `rdec`, `build_query`, `build_answer`, `build_rsel`,
`build_reconstruct` (pseudocode = §4.1–4.5; the same code path at every parameter), with a gate builder that
absorbs negations into truth tables and merges identical gates, and counts the gates (and read nodes) reachable
from the outputs. Small instances: 21 triples `(n0, α, β)` with `α + β ≤ 5`, `d3 ∈ {2, 3, 7}`, full and partial
last rows and single-cell last rows.

- `{"mode": "small_case_test"}` (about 52 s; both modes stay below 200 MB of memory):
  1. **Decoder** `RDEC(M)` alone: count `= F(M)` for `M < 3000` and for every decoder size used at the listed
     points (all `d − 1 ≤ 5·10^5` and all `2^λ − 1`); function on every valid input for `M ≤ 1100`; exhaustive
     replacement scan for `M ≤ 130`.
  2. **Query**: count `= G_Q` for the 21 instances and 5 more with `d3 = 4..8`. On **every** valid index and
     **every** coin vector, `q_1 = z` and `q_2 = z ⊕ (e_{i1}, e_{i2}, e_{i3})`. Exhaustive single-gate replacement
     scan (`{0, 1, a, ¬a, b, ¬b}`, all outputs, all valid executions): no removable gate, for every instance with
     `n0·2^D ≤ 3·10^5` (`d3 = 2, …, 8` all occur).
  3. **Range selector**: count `= RSEL(d)` for every `d = 2..1100`. Function on every `v` for `y = 0` and for
     every unit `y` (so, the output being XOR-linear in `y` for fixed `v`, for all `y`), for `d ≤ 300` and
     `d ∈ {954, 1024}`. Exhaustive scan over all `y ∈ {0,1}^d` and valid `v` for `d ≤ 12`.
  4. **Reconstruction**: count `= G_R` for all 21 instances. Function check and replacement scan over **real
     protocol executions** (`test_reconstruct_real`, §4.5): exhaustive over `(x, i, z)` when
     `2^{n0}·n0·2^D ≤ 6·10^5`, otherwise 20,000 random executions. Also, for `2D ≤ 14`, the function check and
     scan over every answer pair.
  5. **Answer with several blocks**: at `(n0, α, β) = (2w + 5, 7, 6)`, `(3w, 8, 8)` and `(w + 1, 6, 9)`
     (`N = 3, 3, 2`), the answer circuit with read nodes is built; its gate and read counts are checked against
     `G_A` and `N`; and it is evaluated on random databases and queries against the formulas of §1, with all `N`
     blocks read.
  6. **Listed sizes**: the full query and reconstruction circuits of the scored instance (`10^9`, `α = β = 10`)
     are built and counted (`6,290` and `9,331`). At the listed points with `k ≤ 12`, the answer count is summed
     term by term as in §4.3 (row lengths, rows per `b`, per `c`, per `a`) and compared with `4 n0 + 4V − D`.
- `{"mode": "answer_symbolic"}` (about 15 s): for each of the 21 instances, the answer circuit **with its read
  nodes** is evaluated on **every** query vector with every wire a query-determined bit or an XOR-linear form in
  the stored bits; all read addresses are in range; the three answer vectors are checked to be exactly the sets of
  §1 (so the answer is right for **all** databases); the protocol identity of §2 is checked as linear forms for
  every index and every coin vector (instances with `n0·2^D ≤ 6·10^5`); and for the smallest instances
  (`D + n0 ≤ 16`) an exhaustive replacement scan of the answer circuit over every query and every database finds
  no removable gate. Counts `G_A` and read nodes `= N` are checked on all instances.

## 5. The cost theorem

Collecting §4: each server has `S_j = n0`, `R_j = B_j = N`, `U_j = n0`, `G_A,j = 4 n0 + 4V − D`, `G_P,j = 0`,
`C_q,j = C_a,j = D`; the client has `G_Q = F(d1 − 1) + F(d2 − 1) + F(d3 − 1) + D` and
`G_R = D + RSEL(d1) + RSEL(d2) + RSEL(d3) + 2`. Both servers are identical, so

    W = w N + 4 n0 + 4V − D,   S = n0,   C = 2D,   L = G_Q + G_R,   P = n0,

with perfect correctness and privacy, exact (not bounds) for every `(n0, α, β)` in the range. `costs.py` evaluates
exactly these expressions (`point`, `F`, `RSEL`, `GA_formula`, `GQ_formula`, `GR_formula`).

**No padding (rules §5).** (1) Every stored bit is used (§4.3). (2) Every query bit is used (`s^1_a` in row sums,
`s^2_b`, `s^3_c` in masks and `P^2`/`P^3` terms); query bits are independent coins or `z ⊕ [i_m = u]`, never equal
on every execution; answer bits likewise (§4.3). (3) No removable gate or read (§4.1–4.5; the `N` reads are the
only access to distinct blocks). (4) No static duplicate read (distinct constant addresses). (5) No error-only
subcircuit.

## 6. Native points

One native point per grid size, `n0 = 10^k`, `k = 9..24`, with `(α, β)` minimising `C` (`costs.params_for`):

| `k` | `(α, β)` | `d3` | `G_Q` | `G_R` | `W` | `C` | `L` |
|---:|---|---:|---:|---:|---:|---:|---:|
| 9 | (10, 10) | 954 | 6,290 | 9,331 | 5,003,917,074 | 6,004 | 15,621 |
| 10 | (11, 11) | 2,385 | 13,377 | 19,904 | 50,019,531,939 | 12,962 | 33,281 |
| 12 | (13, 13) | 14,902 | 63,392 | 94,833 | 5,000,488,278,638 | 62,572 | 158,225 |
| 16 | (18, 18) | 145,520 | 1,342,872 | 2,013,787 | ≈ 5.00·10^16 | 1,339,616 | 3,356,659 |
| 24 | (26, 27) | 111,022,303 | 624,762,135 | 937,134,868 | ≈ 5.00·10^24 | 624,697,790 | 1,561,897,003 |

(`S = P = n0`; the table shows 5 of the 16 listed points, `costs.py` mode `size` prints any `k`.) No direct sums are
nominated. The scored headline is `k = 9`.

## 7. Relation to published work, and what is new

- **Source.** The protocol is the two-server cube scheme of Chor, Goldreich, Kushilevitz and Sudan (*Private
  Information Retrieval*, FOCS 1995 / J. ACM 1998, the `O(n^{1/3})` two-server scheme obtained from the
  eight-server cube scheme with the covering code `{000, 111}` of radius 1). In the usual description each server
  also sends its own bit `X(S_1, S_2, S_3)`; it occurs four times per server in the XOR and cancels, so it is
  omitted here, giving `C_a = d1 + d2 + d3`.
- **What is new here.** The exact circuit-level instantiation in the block model: a power-of-two/ceiling cube
  shape (`d1 = 2^α`, `d2 = 2^β`, `d3 = ⌈n0/2^{α+β}⌉`) whose index fields are wiring and whose storage is exactly
  `n0`; a server evaluation in `4 n0 + 4V − D` gates (row sums shared by two of the three marginals, row masks for
  the third); a range-aware decoder (`F`, no restricted-range redundancy) and a range selector (`RSEL`, about
  `2d` gates instead of `3(d − 1)` for a multiplexer tree) for the client; and exact counts for every parameter.
- **Regime.** Storage `S = n` (every storage budget, including `σ = 1`), communication `≈ 6 n^{1/3}` and client
  work `≈ 15 n^{1/3}`, at server work `≈ 5n`.
