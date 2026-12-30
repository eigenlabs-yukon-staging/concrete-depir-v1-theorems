# Split full download: two-server PIR with each server storing half the database, `S = P = ⌈n/2⌉`, `W ≈ n/2`

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the circuits described.
> `costs.py` evaluates the cost theorem (§5), builds the answer and reconstruction circuits with the procedures of
> §4, and checks counts and functions on small cases and counts at the listed points (§4.5). The scored point is
> `n0 = n = 10^9`.

Notation. `w = 32768 = 2^15`. `bitlen(M)` is the number of binary digits of `M ≥ 1`, and `[P]` is 1 if `P` holds and
0 otherwise. Database bits are `x_0, …, x_{n0−1}`.

## 0. The theorem

**Range.** Every integer `n0 ≥ 2`. Put `h = ⌈n0/2⌉`. Server 2 stores the low half `x[0, h)` and server 1 the high
half `x[h, n0)`, so `S_2 = h` and `S_1 = n0 − h`. Rules §2 allows this: "The two structures may differ, and each is
computed by its own circuit." Rules §4.3 states the storage floor `⌈n/2⌉` for exactly this situation ("when the two
servers may store different structures (`S_1 + S_2 ≥ n`)").

**Theorem.** For every integer `n0 ≥ 2`, the split-download scheme of §1 is perfectly correct and perfectly private.
Its per-server quantities, for `j = 1, 2`, are:

| quantity | value |
|---|---|
| `S_j` | `S_1 = n0 − h`, `S_2 = h` |
| `R_j = B_j` | `⌈S_j / w⌉` |
| `U_j` | `S_j` |
| `G_A,j` | `0` |
| `G_P,j` | `0` |
| `C_q,j` | `0` |
| `C_a,j` | `S_j` |

The client counts are `G_Q = 0` and `G_R = RSEL(n0)`, where `RSEL(d) = 2d + 2G − 3 + F(2^λ − 1) − [d mod 2^λ = 1]`,
with `λ = ⌈bitlen(d − 1)/2⌉`, `G = ⌈d/2^λ⌉`, and `F` the range-decoder count of §4.1. Hence, since `S_2 ≥ S_1`,

    W = w·⌈h/w⌉,   S = h = ⌈n0/2⌉,   C = h,   L = RSEL(n0),   P = h.

**Executable form.** `costs.py` computes these as `sd_costs(n0)` and `point(n0)` for every Python integer `n0 ≥ 2`
(the input is validated: `type(n0) is int` and `n0 ≥ 2`). It builds the circuits with `build_answer(n0, j)` and
`build_reconstruct(n0)` for any such `n0`.

**Scored instance `n0 = 10^9`.** `h = 500,000,000`, `S_1 = S_2 = 500,000,000`, `R_j = ⌈5·10^8 / 32768⌉ = 15,259`
(15,258 full blocks and a last block of 25,856 bits), `λ = 15`, `G = 30,518`, `F(32767) = 33,236`,
`10^9 mod 2^15 = 18,944 ≠ 1`, so `RSEL(10^9) = 2·10^9 + 61,036 − 3 + 33,236 = 2,000,094,269`:

| | `S` | `R = B` | `U` | `G_A` | `G_P` | `C_q` | `C_a` | `G_Q` | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| each server | 500,000,000 | 15,259 | 500,000,000 | 0 | 0 | 0 | 500,000,000 | | |
| client | | | | | | | | 0 | 2,000,094,269 |

    W = 500,006,912    S = 500,000,000    C = 500,000,000    L = 2,000,094,269    P = 500,000,000.

The board serves `n = 10^9` with this point unchanged (rules §5.1, `n0 = n`). `S = ⌈n/2⌉` is exactly the lower
storage limit of rules §4.3, so the candidate is admissible, and `S ≤ σn` holds for every storage budget
`σ ∈ {1, 1.1, 2, 4, 16, 64}`.

## 1. The scheme

- **Preprocess.** `Preprocess_2(x) = DS_2 = (x_0, …, x_{h−1})` and `Preprocess_1(x) = DS_1 = (x_h, …, x_{n0−1})`,
  stored contiguously from bit position 0: bit `p` of `DS_j` is at position `p` (block `⌊p/w⌋`, offset `p mod w`).
  Writing them costs 1 per stored bit (counted in `P` through `S_j`). No gates, so `G_P,j = 0`. No coins.
- **Query.** The client sends nothing: `q_1` and `q_2` are the empty string (`C_q,j = 0`). The query circuit has no
  gates (`G_Q = 0`) and uses no coins.
- **Answer.** Server `j` has `R_j = ⌈S_j/w⌉` read nodes, read node `t` at the constant address `t` (base `t`,
  empty offset), `t = 0, …, R_j − 1`. Its answer `a_j` is the `S_j` wires carrying stored positions `0, …, S_j − 1`,
  in order: all `w` output wires of reads `0, …, R_j − 2`, and the first `S_j − (R_j − 1)w` output wires of read
  `R_j − 1`. The remaining wires of the last read are positions at or beyond `S_j`. They read as constant zeros
  (rules §3), are not stored, and feed nothing. So `a_j = DS_j` and `C_a,j = S_j`. There are no gates (`G_A,j = 0`).
- **Reconstruct.** On the `ℓ = bitlen(n0 − 1) = ⌈log₂ n0⌉` index wires (rules §3) and the answers, the client forms
  `y = (a_2 ‖ a_1)` (wiring only: `y_u = a_2[u]` for `u < h`, `y_u = a_1[u − h]` for `u ≥ h`) and outputs
  `RSEL(n0)(y, i)` (§4.3).

## 2. Correctness

`a_2 = x[0, h)` and `a_1 = x[h, n0)`, so `y_u = x_u` for every `u ∈ [0, n0)`, on every execution. `RSEL(n0)`
outputs `y_i` for every valid `i ∈ [0, n0 − 1]` (§4.3), which is `x_i`. The scheme uses no coins and has no failure
event, so it is perfectly correct (`ε_c = 0`).

## 3. Privacy

Server `j` receives `q_j`, the empty string, for every index `i` and every value of the client's coins (there are
none). So the distribution of a server's view is the same point mass for every index, and the statistical
distance between any two indices is exactly 0 (`ε_p = 0`, perfect privacy). The servers do not interact and use
no coins.

## 4. Circuits and exact counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free. No circuit below
has a constant input, two equal inputs or a standalone NOT. Distinct gates have distinct (truth table, input pair),
so none merge. Every gate feeds an output.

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

Mechanically, `costs.py` (mode `client_test`, `test_rdec`) checks `RDEC(M)` on its own: count `= F(M)` for every
`M < 3000` and for the low-decoder sizes `2^λ − 1 ≤ 5·10^5` used at the listed points; function on every valid
input for `M ≤ 1100` (this exercises every branch of the construction, including the top row with `R = 0`); and an
exhaustive replacement scan over all valid inputs, observing all `M + 1` outputs, for `M ≤ 130`.
### 4.2 Answer: `R_j = B_j = ⌈S_j/w⌉`, `U_j = S_j`, `G_A,j = 0`, `C_a,j = S_j`

- *Reads.* Read node `t` addresses block `t ∈ [0, ⌈S_j/w⌉)`, which is the range required by rules §3 on every
  execution. The addresses are constants, pairwise distinct, so `B_j = R_j = ⌈S_j/w⌉` on every execution.
- *Used bits.* Every stored position `p < S_j` is output wire `p mod w` of read `⌊p/w⌋`, and that wire is an
  answer wire, so it feeds an output. Hence every stored bit is used on every execution and `U_j = S_j`. There are
  no alignment gaps: one structure per server, starting at position 0.
- *Gates.* None: the answer wires are read-node outputs. `G_A,j = 0`, so `W_j = w·R_j`.
- *Layout.* Bit `p` of `DS_j` is at position `p`. So the `S_j` stored bits occupy blocks `0, …, ⌈S_j/w⌉ − 1`,
  and the last block holds `S_j − (⌈S_j/w⌉ − 1)w ∈ [1, w]` stored bits.

At `10^9` each server has `15,259` reads, so `W_j = 32768 · 15,259 = 500,006,912`.

`costs.py` (`test_answer`) builds both answer circuits for 46 small `n0` (2 to 40, 64, 65, 100, 257, 1000, 1025, 4097)
and six `n0` spanning one to four blocks per server, with full and partial last blocks (`w`, `w + 1`, `2w`,
`2w + 1`, `3w + 5`, `4w − 1`). It checks:
- gate count 0 and read count `⌈S_j/w⌉`;
- the read addresses are exactly `0, …, R_j − 1` with empty offsets, all in range;
- on random databases, evaluated with the read nodes, the answer equals the stored half.

### 4.3 The range selector `RSEL(d)`: `2d + 2G − 3 + F(2^λ − 1) − [d mod 2^λ = 1]` gates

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

`costs.py` (`test_rsel`) checks the count for every `d ≤ 1100`, the function on every `v` for `y = 0` and every unit
vector `y` for `d ≤ 300`, and an exhaustive replacement scan over every `y ∈ {0,1}^d` and every valid `v` for
`d ≤ 12` (covering `G = 1`, odd list lengths in the mux tree, and `e = 1`: `d = 5, 9`).
### 4.4 Reconstruction: `G_R = RSEL(n0)`, `G_Q = 0`

The reconstruction circuit is `RSEL(n0)` applied to `y = (a_2 ‖ a_1)` and the `ℓ = bitlen(n0 − 1)` index wires.
The concatenation is wiring, so `G_R = RSEL(n0)`. `RSEL` needs `d ≥ 2` and an index on `bitlen(d − 1)` wires: here
`d = n0 ≥ 2`, and the index has exactly `bitlen(n0 − 1)` wires, as rules §3 prescribes for the index. There is no
query circuit: `G_Q = 0`.

*No removable gate, over real executions.* The reconstruction's inputs are the answers actually produced (and the
index). Over protocol executions `(x, i)`, `(a_2 ‖ a_1) = x` ranges over **all** of `{0,1}^{n0}` and `i` over all of
`[0, n0 − 1]`. So the real executions of the reconstruction circuit are exactly the full domain
`{0,1}^d × [0, d − 1]` of `RSEL(d)` with `d = n0`. The full-domain argument of §4.3 (every gate separated from its
six replacements by some `(y, v)`) therefore applies verbatim. It uses only executions in this domain, so no gate of
the reconstruction is removable, and no gate equals another existing wire or its negation on every execution.

`costs.py` (`test_reconstruct`) checks the count `= RSEL(n0)` for all 46 small `n0`. For `n0 ≤ 12` it runs the
function check and the exhaustive single-gate replacement scan over **every** protocol execution (every database
`x ∈ {0,1}^{n0}` and every index `i`, with the answers `a_1 = x[h, n0)`, `a_2 = x[0, h)` that the servers send).
For larger `n0` it checks the function on every index for random databases. `test_protocol` runs the whole
protocol: answer circuits with read nodes, then reconstruction. It uses random databases at
`n0 ∈ {5, 33, 1000, 2w + 1, 4w − 1}`, with every index for `n0 ≤ 1000` and 304 indices otherwise (including
`0, h − 1, h, n0 − 1`).

### 4.5 Cost script and small-case tests (rules §8.5)

`costs.py` builds every circuit with the procedures `rdec`, `build_rsel`, `build_answer` and `build_reconstruct`.
The pseudocode is §1 and §4.1–4.4, and the same code path runs at every parameter. The gate builder absorbs
negations into truth tables and merges identical gates. It counts the gates and read nodes reachable from the
outputs.

- `{"mode": "client_test", "k": 9}` (about 11 s, 57 MB peak): `test_rdec` (§4.1) and `test_rsel` (§4.3).
- `{"mode": "protocol_test", "k": 9}` (about 7 s, 180 MB peak), the tests of §4.2 and §4.4 plus `test_listed`:
  - at all 16 listed points it checks `S_1 + S_2 = n0`, `max_j S_j = ⌈n0/2⌉` and
    `(R_j − 1) w < S_j ≤ R_j w`, with `B_j = R_j`, `U_j = S_j`, `G_A,j = G_P,j = C_q,j = 0` and `C_a,j = S_j`;
  - it recomputes `RSEL(n0)` group by group from §4.3 and checks it against `G_R`, with `G_Q = 0`;
  - it builds and counts the reconstruction circuit at `n0 = 2^16 + 3` and `n0 = 100,000`.

  The mode also prints the listed point at `10^k` as a checker record, like mode `size`.
- `small_case_test()` (also as `{"mode": "small_case_test", "k": 9}`, about 17 s) runs `client_test()` and
  `protocol_test()`; it is the `small_case_test()` callable required by rules §9.
- `{"mode": "size", "k": K}` prints the listed point at `10^K` as a checker record.

## 5. The cost theorem

Collecting §1–§4:
- server 1: `S_1 = n0 − h`;
- server 2: `S_2 = h`;
- each server: `R_j = B_j = ⌈S_j/w⌉`, `U_j = S_j`, `G_A,j = G_P,j = C_q,j = 0` and `C_a,j = S_j`;
- client: `G_Q = 0` and `G_R = RSEL(n0)`.

Since `S_2 = h ≥ S_1`, the larger server is server 2 in every cost:

    W = w⌈h/w⌉,   S = h,   C = h,   L = RSEL(n0),   P = h,

with perfect correctness and privacy, exact (not bounds) for every integer `n0 ≥ 2`. `costs.py` evaluates exactly
these expressions (`sd_costs`, `point`, `scores`, `RSEL`, `F`).

**No padding (rules §5).**
1. Every stored bit is used on every execution (§4.2).
2. There are no query bits. Every answer bit `a_j[u]` is a distinct database bit. It is the selected bit (the
   output) when `i` is its index, so the client does not ignore it on every execution. No two answer bits are equal
   on every execution (they are distinct database bits).
3. No removable gate (§4.3, §4.4). No removable read: read `t` carries stored bits `tw, …` that are output, and no
   other wire carries them.
4. No static duplicate read: the constant addresses are pairwise distinct.
5. No subcircuit that only adds error or leakage: there is no error and no leakage.

**Storage limits (rules §4.3).** At grid size `n` with `n0 = n`, `S = ⌈n/2⌉` meets the lower limit with equality and
is far below the upper limit.

## 6. Native points

One native point per grid size, `n0 = 10^k`, `k = 9..24`. All have `S_1 = S_2 = S = C = P = 5·10^{k−1}`:

| `k` | `S = C = P` | `R_j` | `W` | `L = G_R` |
|---:|---:|---:|---:|---:|
| 9 | 500,000,000 | 15,259 | 500,006,912 | 2,000,094,269 |
| 10 | 5,000,000,000 | 152,588 | 5,000,003,584 | 20,000,284,545 |
| 11 | 50,000,000,000 | 1,525,879 | 50,000,003,072 | 200,000,907,459 |
| 12 | 500,000,000,000 | 15,258,790 | 500,000,030,720 | 2,000,002,958,163 |
| 16 | 5·10^15 | 152,587,890,625 | 5,000,000,000,000,000 | 20,000,000,283,254,493 |
| 24 | 5·10^23 | 15,258,789,062,500,000,000 | 5·10^23 | 2,000,000,000,002,918,503,132,951 |

The table shows 6 of the 16 listed points; `costs.py` mode `size` prints any `k`. No direct sums are nominated. The
scored headline is `k = 9`.

## 7. Relation to published work, and what is new

- **Full download.** Sending the whole database is the folklore baseline of PIR: perfect privacy, no query, `n`
  bits of answer. Chor, Goldreich, Kushilevitz and Sudan (*Private Information Retrieval*, FOCS 1995 /
  J. ACM 1998) show it is optimal for a single server with information-theoretic privacy. In the rules' own
  example (§4.2) the client selects the bit with a multiplexer tree.
- **What is new here.** The two servers of this model may store *different* structures, and the storage floor of
  rules §4.3 is `⌈n/2⌉`. Splitting the download is the simplest scheme that meets that floor:
  - each server stores and sends one half;
  - each server's cost is half of a full download in `W`, `S`, `C` and `P`;
  - the client selects with the range selector `RSEL(n0)` of my earlier submissions (about `2n` gates, against
    `3(n − 1)` for the multiplexer tree).

  The point gives the lowest possible storage `S = ⌈n/2⌉` and preprocessing `P = ⌈n/2⌉`. Within every storage
  budget `σn` with `σ ≤ 2`, it also gives server work `W ≈ n/2`: lower than any scheme that has to read the whole
  database on one server (`W ≥ n`).
- **Remark (informal, not part of the theorem).** With disjoint structures (`S_1 + S_2 = n0`), a server's answer is
  the only source of its half. So communication `C ≈ n/2` is the price of storage at the floor. Schemes with
  smaller `C`, such as my earlier telescoping-XOR and cube submissions, store at least `n0` bits per server.
