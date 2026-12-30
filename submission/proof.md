# Telescoping-XOR two-server PIR with storage exactly n0

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the circuits
> described. `costs.py` evaluates the cost theorem (§5 below), builds the query, answer and reconstruction
> circuits with the procedures of §4, and checks counts and functions on small cases (§4.5). It lists one native
> point per grid size, `n0 = 10^k` (`k = 9..24`); the scored point is `n0 = 10^9`.

Notation. `w = 32768 = 2^15` (one block). `bitlen(M)` is the number of binary digits of `M ≥ 1`
(`bitlen(1) = 1`). `[a, b]` is an integer interval. `⊕` is XOR. `e_t` is the unit vector with a 1 in coordinate
`t`. All logarithms are base 2. A *literal* is a wire or its negation; negations of internal wires are always
absorbed into the 4-bit truth table of the consuming two-input gate, so the circuits below contain **no standalone
NOT gate**.

## 0. The theorem

**Theorem.** Let `n0` be an integer with `n0 > w`. Put

    N = ⌈n0 / w⌉ ≥ 2,      r = n0 − (N − 1)·w ∈ [1, w],      h = bitlen(N − 1) ≥ 1.

There is a two-server PIR scheme for databases of `n0` bits, with **perfect correctness** and **perfect privacy**
(`ε_c = ε_p = 0`), whose circuits have, for each server `j ∈ {1, 2}` (both servers are identical),

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `n0` |
| `R_j` (read nodes) | `N` |
| `B_j` (distinct blocks read, worst case) | `N` |
| `U_j` (distinct stored bits used, worst case) | `n0` |
| `G_A,j` (answer gates) | `(N − 1) + w·(N − 2) + 2r` |
| `G_P,j` (preprocessing gates) | `0` |
| `C_q,j`, `C_a,j` (message lengths) | `N`, `w` |

and, for the client,

    G_Q = F(N − 1) + N,
    G_R = w + 2^7·(2^9 − 1) + F(255) + 3·(2^7 − 1) = 3·w + 557 = 98,861,

where `F : {1, 2, 3, …} → ℕ` is defined by the exact recursion

    F(1) = 0,    F(2) = 1,
    F(M) = F(2^{κ} − 1) + F(⌊M / 2^{κ}⌋) + (M + 1) − [M mod 2^{κ} = 0]     for M ≥ 3,
           where κ = ⌊bitlen(M) / 2⌋ ≥ 1

(`[·]` is 1 if the condition holds and 0 otherwise). `F(255) = 304`. Every argument on the right is smaller than
`M` and at least 1, so `F` is well defined; `F(M)` is the number of gates of the range decoder of §4.1.
Hence the scored costs are

    W = w·N + G_A = 2·n0 + N − 1,     S = n0,     C = N + w,
    L = F(N − 1) + N + 98,861,        P = n0,

with error bounds `ε_c = ε_p = 0` (perfect). (Indeed `w·N + w·(N − 2) + 2r = 2·(w·(N − 1) + r) = 2·n0`.)

**Range.** The theorem is claimed for **every** integer `n0 > w`; there is no other side condition. (For
`n0 ≤ w` the scheme is not defined and nothing is claimed.)

**The scored instance, `n0 = 10^9`.** `N = 30,518`, `r = 18,944`, `h = 15`, `F(30,517) = 30,968`:

| | `S` | `R = B` | `U` | `G_A` | `G_P` | `C_q` | `C_a` | `G_Q` | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| each server | 1,000,000,000 | 30,518 | 1,000,000,000 | 1,000,016,693 | 0 | 30,518 | 32,768 | | |
| client | | | | | | | | 61,486 | 98,861 |

    W = 2,000,030,517    S = 1,000,000,000    C = 63,286    L = 160,347    P = 1,000,000,000.

The board serves `n = 10^9` with this native point unchanged (padding conversion, rules §5.1, `n0 = n`). It lies
within every storage budget `σ ∈ {1, 1.1, 2, 4, 16, 64}` (`S = n`).

## 1. The scheme

**Index.** The index `i ∈ [0, n0 − 1]` arrives as `ℓ = ⌈log₂ n0⌉` wires holding its binary value. Since
`n0 − 1 = (N − 1)·w + (r − 1)` with `0 ≤ r − 1 < w` and `N − 1 ≥ 1`, `ℓ = bitlen(n0 − 1) = 15 + h`. The low 15
wires are the **copy number** `c = i mod w ∈ [0, w − 1]`, and the remaining `h` wires are the **block number**
`t = ⌊i / w⌋ ∈ [0, N − 1]`. Both are wiring (`w = 2^15`). Every pair `(t, c)` with `t ≤ N − 2`, and every pair
`(N − 1, c)` with `c ≤ r − 1`, is the image of exactly one valid index.

**Layout of `DS_j` (both servers identical).** `DS_j = x`: bit `i` of the database is stored at position `i`.
So `S_j = n0`, block `k ∈ [0, N − 2]` holds the full `w` bits `x_k := (x_{kw}, …, x_{kw + w − 1})`, and the last
block `N − 1` holds the `r` bits `x_{(N−1)w}, …, x_{n0 − 1}` at its positions `0, …, r − 1`; its positions
`r, …, w − 1` are at or beyond `S_j` and read as constant zeros (rules §3). We write `x_k[p]` for position `p` of
block `k` (so `x_{N−1}[p] = 0` for `p ≥ r`). `⌈S_j / w⌉ = N`, so valid block addresses are `[0, N − 1]`.
There is a single structure per server, no copies and no alignment gaps.

**Preprocessing.** Store `x`. No gates (`G_P,j = 0`), `P_j = S_j = n0`.

**Query.** The client draws `N` independent fair coins `z = (z_0, …, z_{N−1})` and sends

    q_1 = z,        q_2 = z ⊕ e_t        (each `N` bits).

It keeps `c` (wiring) as its state: the low 15 index wires go straight to the reconstruction circuit and are
not inputs of the query circuit.

**Answer (server `j`, query `q = q_j`).**
1. *Prefix parities.* `b_0 = q_0` and `b_k = b_{k−1} ⊕ q_k` for `k = 1, …, N − 1`, i.e.
   `b_k = q_0 ⊕ … ⊕ q_k`.
2. *Reads.* For `k = 0, …, N − 2`, read node `ρ_k` has offset wire `b_k` (one wire) and constant base `k`, so it
   reads block `k + b_k ∈ {k, k + 1} ⊆ [0, N − 1]`. Read node `ρ_{N−1}` has the empty offset and constant base
   `N − 1`: a read at a constant address in the sense of rules §3 (it always reads block `N − 1`).
3. *Output.* For every position `p ∈ [0, w − 1]`:

       a_p = ρ_0[p] ⊕ ρ_1[p] ⊕ … ⊕ ρ_{N−2}[p] ⊕ (¬b_{N−1} ∧ ρ_{N−1}[p])     if p < r,
       a_p = ρ_0[p] ⊕ ρ_1[p] ⊕ … ⊕ ρ_{N−2}[p]                             if p ≥ r,

   where `ρ_k[p]` is output wire `p` of read node `ρ_k`. (For `p ≥ r`, `ρ_{N−1}[p]` is the constant 0, so the term
   is omitted; the output wires `ρ_{N−1}[p]`, `p ≥ r`, are not used.) The answer is `a = (a_0, …, a_{w−1})`.

In words: the server XORs one block from each "window" `{k, k + 1}`, chosen by the parity of its query prefix,
plus the last block masked by the complement of the full parity.

**Reconstruction.** `y = a^{(1)} ⊕ a^{(2)}` (bitwise, `w` XORs), then output `y_c` by the selector of §4.4.

## 2. Correctness

Fix `x`, `i = (t, c)` and `z`. Let `b^{(1)}_k, b^{(2)}_k` be the prefix parities of the two servers. Since
`q_2 = q_1 ⊕ e_t`,

    b^{(1)}_k ⊕ b^{(2)}_k = (e_t)_0 ⊕ … ⊕ (e_t)_k = [k ≥ t].                                         (1)

**Lemma 1.** For every position `p`, `a^{(1)}_p ⊕ a^{(2)}_p = x_t[p]`.

*Proof.* Pair the terms of the two answers read by the same read node. For `k ≤ N − 2` with `k < t`, both
servers have the same `b_k` by (1), so `ρ_k` reads the same block on both and the two terms cancel. For
`t ≤ k ≤ N − 2`, the two servers' `b_k` differ by (1), so one reads block `k` and the other block `k + 1`; the
pair contributes `x_k[p] ⊕ x_{k+1}[p]`. For the last term, `b^{(1)}_{N−1} ≠ b^{(2)}_{N−1}` (because
`N − 1 ≥ t`), so exactly one of `¬b^{(1)}_{N−1}`, `¬b^{(2)}_{N−1}` is 1 and the pair contributes
`x_{N−1}[p]`; for `p ≥ r` this term is absent on both servers, which is the same since `x_{N−1}[p] = 0` there.
Altogether

    a^{(1)}_p ⊕ a^{(2)}_p = ⊕_{k = t}^{N−2} (x_k[p] ⊕ x_{k+1}[p]) ⊕ x_{N−1}[p] = x_t[p] ⊕ x_{N−1}[p] ⊕ x_{N−1}[p] = x_t[p],

by telescoping (for `t = N − 1` the sum over `k` is empty and the result is `x_{N−1}[p]` directly). ∎

Hence `y_c = x_t[c]`. If `t ≤ N − 2` this is `x_{tw + c} = x_i`; if `t = N − 1` then `c ≤ r − 1` (validity of
`i`) and again `y_c = x_{(N−1)w + c} = x_i`. The selector outputs `y_c` (§4.4), so the client outputs `x_i` for
**every** database, index and coin vector: `ε_c = 0`.

## 3. Privacy

Servers use no coins; server `j`'s view is `DS_j = x` (independent of `i`), the query `q_j`, and the blocks read
and the answer, which are deterministic functions of `x` and `q_j`. `q_1 = z` is uniform on `{0,1}^N`. For every
fixed `t`, `z ↦ z ⊕ e_t` is a bijection of `{0,1}^N`, so `q_2` is uniform on `{0,1}^N` too. Therefore, for every
`x` and every two indices `i, i'`, each server's complete view has exactly the same distribution: `ε_p = 0`.

## 4. Circuits and exact counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free. No circuit
below contains a constant input, a gate with two equal inputs, or a standalone NOT gate; distinct gates have
distinct (truth table, input pair), so no two gates merge, and every gate feeds an output (shown per circuit).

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
for the query circuit at every `N = 2, …, 64` (§4.5).

### 4.2 Query: `G_Q = F(N − 1) + N`

Inputs: the `h = bitlen(N − 1)` wires of `t ∈ [0, N − 1]` and the `N` coins. `q_1 = z` is wiring. `RDEC(N − 1)`
computes `d_u = [t = u]` (`F(N − 1)` gates), and `q_{2,u} = z_u ⊕ d_u` is one XOR (or XNOR, when `d_u` is a
negated literal, e.g. `N = 2`) per `u ∈ [0, N − 1]`: `N` gates. Total `G_Q = F(N − 1) + N`.

*No removable gate.* An output gate `z_u ⊕ d_u` differs from `0`, `1`, `z_u`, `¬z_u` (vary `t` with `z_u` fixed)
and from `d_u`, `¬d_u` (vary `z_u`). It is the only wire other than the coin `z_u` itself that depends on `z_u`
(coins enter no other gate), so it equals no other existing wire or its negation. A decoder gate: by Lemma 2 its
replacement changes some `d_u` at some valid `t`, hence the output `q_{2,u}` for every `z`; by Lemma 2b it equals
no other wire. Every decoder output `d_u` feeds `q_{2,u}`, so every gate feeds an output.

### 4.3 Answer: `G_A,j = (N − 1) + w·(N − 2) + 2r`, `R_j = B_j = N`, `U_j = n0`

- *Prefix parities:* `b_1, …, b_{N−1}`: `N − 1` XOR gates (`b_0 = q_0` is a wire).
- *Read nodes:* `N` (`ρ_0, …, ρ_{N−1}`). Offsets are the single wires `b_k` (an unsigned 1-bit number) and the
  bases are the constants `k`; every address lies in `[0, N − 1] = [0, ⌈S_j/w⌉ − 1]` on every execution.
- *Output:* for `p < r` the `N` terms `ρ_0[p], …, ρ_{N−2}[p], (¬b_{N−1} ∧ ρ_{N−1}[p])` are combined by one AND
  (the negation of `b_{N−1}` is absorbed into its truth table) and `N − 1` XORs (a left-to-right chain): `N`
  gates. For `p ≥ r` the `N − 1` terms `ρ_0[p], …, ρ_{N−2}[p]` take `N − 2` XORs (for `N = 2`: none,
  `a_p = ρ_0[p]` is a wire). Total `r·N + (w − r)·(N − 2) = w·(N − 2) + 2r`.

So `G_A,j = (N − 1) + w·(N − 2) + 2r` (e.g. `N = 2`: `1 + 2r`, with `b_1 = q_0 ⊕ q_1` and `2r` output gates).

*Distinct blocks.* The read blocks are among `[0, N − 1]`, so at most `N` are distinct, and the query `q = 0`
(all `b_k = 0`) reads blocks `0, 1, …, N − 1`, all distinct: `B_j = N` (worst case, exact).
*Used bits.* Every stored position below `S_j` is used: position `p` of block `k ≤ N − 2` is output wire `p` of
`ρ_k` when `b_k = 0`, and that wire feeds an XOR of the chain for `a_p` (or is the output `a_p` itself when
`N = 2` and `p ≥ r`); position `p < r` of block `N − 1` is output wire `p` of `ρ_{N−1}`, which feeds the AND.
So `U_j = n0 = S_j` (exact).

*No removable gate or read.* (i) A prefix gate `b_k` (`1 ≤ k ≤ N − 1`): any replacement (`0`, `1`, `b_{k−1}`,
`¬b_{k−1}`, `q_k`, `¬q_k`) differs from `b_k` on some query `q` (all of `{0,1}^N` occur as queries). If the value
of `b_k` is flipped on a query, then every later parity `b_{k'}`, `k' ≥ k`, flips too, so the reads
`ρ_k, …, ρ_{N−2}` switch between blocks `k' ` and `k' + 1` and the mask of the last term flips; exactly as in
Lemma 1 the answer changes by `⊕_{k' = k}^{N−2} (x_{k'} ⊕ x_{k'+1}) ⊕ x_{N−1} = x_k` on positions `p < r`, and by
`x_k[p]` on positions `p ≥ r` as well. Choosing a database with `x_k ≠ 0` makes the change visible.
(ii) The AND `g = ¬b_{N−1} ∧ ρ_{N−1}[p]` (`p < r`): with `b_{N−1} = 0` and `x_{N−1}[p] = 1`, `g = 1`
differs from `0`, `¬ρ_{N−1}[p]` and `b_{N−1}`; with `b_{N−1} = 0` and `x_{N−1}[p] = 0`, `g = 0` differs from `1` and from
the literal `¬b_{N−1}` (value 1); with `b_{N−1} = 1` and `x_{N−1}[p] = 1`, `g = 0`
differs from `ρ_{N−1}[p]`, `b_{N−1}` (value 1) and `1`. Each difference reaches `a_p` through XORs only.
(iii) A chain XOR `g = s ⊕ v` at position `p` (with `s` the chain value of the first terms and `v` the next
term): take the query `q = 0`, for which `ρ_k` reads block `k` for every `k`, so `s` and `v` are XORs of
**disjoint** sets of stored bits (positions `p` of different blocks; for the last term `v = x_{N−1}[p]` since
`¬b_{N−1} = 1`); choosing those bits makes `(s, v)` take all four values, so `g` differs from each of `s`,
`¬s`, `v`, `¬v`, `0`, `1` on some database, and the difference propagates to `a_p` through XORs only.
*Other existing wires.* For a fixed query every wire of the answer circuit is either a function of the query
alone (the parities `b_k`, `b_k = q_0 ⊕ … ⊕ q_k`; these are pairwise distinct non-constant functions, and differ
from the input literals `q_k`, `¬q_k` for `k ≥ 1`) or an XOR-linear form in the stored bits: at `q = 0` the chain
gate after `m` terms at position `p` is `x_0[p] ⊕ … ⊕ x_{m−1}[p]` (the AND `¬b_{N−1} ∧ ρ_{N−1}[p]` is
`x_{N−1}[p]`). These forms are pairwise distinct and distinct from every single read wire and from every
negation and constant, and a database-dependent wire never equals a query-only wire. So no gate equals another
existing wire or its negation on every execution. (`costs.py` mode `answer_symbolic` checks the linear forms of
every wire for every query at small `n0`.) (iv) Reads: `ρ_k` feeds the
chains, and no two read nodes always address the same block (`ρ_k` reads `k` when `b_k = 0`). No answer bit is
ignored by the client, and no two answer bits are equal on every execution (they depend on different positions).

### 4.4 Reconstruction: `G_R = 98,861`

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

### 4.5 Cost script and small-case test (rules §8.5)

`costs.py` builds the circuits with the procedures `rdec`, `build_query`, `build_answer`, `build_selector`,
`build_reconstruct` (pseudocode = §4.1–4.4; one code path at every parameter), using a gate builder that absorbs
negations into truth tables and merges identical gates, and counts the gates (and read nodes) reachable from the
outputs. `small_case_test()` checks:

1. **Query, exhaustive** for `N = 2, …, 10` (smallest `n0 = (N − 1)w + 1` of each `N`): gate count `= F(N − 1) + N`;
   on **every** valid `t ∈ [0, N − 1]` and **every** coin vector `z ∈ {0,1}^N`, `q_1 = z` and `q_2 = z ⊕ e_t`; and an
   exhaustive single-gate replacement scan (`{0, 1, a, ¬a, b, ¬b}` against all outputs on all valid `(t, z)`):
   no removable gate.
2. **Decoder** `RDEC(M)` for every `M = 1, …, 1100` and `M ∈ {2047, 2048, 4095, 4096, 4097, 30517}`: gate count
   `= F(M)` and `d_v = [t = v]` on every valid `t`. This covers all branches of `rdec` (`M = 1`, `M = 2`, `R = 0`,
   `R ≠ 0`) used at every listed point.
3. **Query gate count at `n0 = 10^9` and `10^10`** (built in full): `61,486` and `611,609`, equal to the formula.
4. **Reconstruction**: gate count `= 98,861`; bit-sliced over **all** `c ∈ [0, w − 1]` simultaneously, for 9 answer
   pairs (random, one-hot at both ends, all-ones), the output is `y_c`.
5. **End-to-end protocol** for `n0 ∈ {w+1, w+18944, 2w, 2w+1, 3w−7, 3w, 4w−1}` (`N = 2, 3, 4`; both
   `r = w` and `r < w`), two random databases each: answer gate count `= G_A` and read nodes `= N`; the answer
   circuit is evaluated **with its read nodes** on **every** query vector in `{0,1}^N` (every address checked to lie
   in `[0, N − 1]`); for **every** `t` and **every** `z` the query circuit's outputs are fed to both servers and
   `a^{(1)} ⊕ a^{(2)} = x_t` at all `w` positions; and the full pipeline including reconstruction returns `x_i`
   for sampled `c` (including `c = r − 1` in the last block).
6. The closed forms used by `point()` agree with `W = 2n0 + N − 1` at all 16 listed points.

7. **Answer circuit for ALL databases** (separate initial run, `{"mode": "answer_symbolic"}`, about 20 s): for
   `n0 ∈ {w+1, w+18944, 2w, 2w+1, 3w−7, 4w−1}` and **every** query vector `q ∈ {0,1}^N`, the answer circuit is
   evaluated symbolically — every wire is either a bit determined by `q` or an XOR-linear form in the stored bits
   (a set of positions plus a constant); read addresses must be query-determined and lie in `[0, N − 1]`, and a
   gate with two database-dependent inputs must be XOR/XNOR. For every `t` and every `z`, the linear forms of
   `a(z) ⊕ a(z ⊕ e_t)` are checked to equal exactly `{position t·w + p}` (or `∅` beyond `n0`) at all `w`
   positions, which proves `a^{(1)} ⊕ a^{(2)} = x_t` for **every** database at these sizes.

The test passes in about 17 s (`{"mode": "small_case_test"}`). In addition, the challenge's shipped scanner
`checkers/odc_scan.py` (`scan_circuit_odc`, exact single-gate output-level scan over all valid `(t, z)`) was run
locally on the query circuit for **every** `N = 2, …, 64` with `max_exact_vectors = 6·10^7` (the default budget of
`2·10^6` suffices only up to `N = 32`, because the coins `z` are themselves outputs `q_1` and are therefore
enumerated), both in the default mode (`{0, 1, a, ¬a, b, ¬b}` and absorbable NOTs) and in `full=True` mode (also
every existing non-descendant wire and its negation): 0 findings. Lemmas 2, 2b and §4.2 cover every `N`.

## 5. The cost theorem

Collecting §4: each server has `S_j = n0`, `R_j = B_j = N`, `U_j = n0`, `G_A,j = (N − 1) + w(N − 2) + 2r`,
`G_P,j = 0`, `C_q,j = N`, `C_a,j = w`; the client has `G_Q = F(N − 1) + N` and `G_R = 98,861`. Both servers are
identical, so

    W = w·N + (N − 1) + w·(N − 2) + 2r = 2·n0 + N − 1,   S = n0,   C = N + w,
    L = F(N − 1) + N + 98,861,                           P = n0,

with perfect correctness and perfect privacy. These are exact values (not bounds) for the circuits described,
for every `n0 > w`. `costs.py` evaluates exactly these expressions (`point(n0)`, `F`, `GA_formula`, `GQ_formula`,
`GR_formula`).

**No padding (rules §5).** (1) Every stored bit is used (§4.3, `U_j = S_j`). (2) Every query bit is used (`q_0`
is the offset of `ρ_0` and feeds `b_1`; `q_k` feeds `b_k`); no two query bits are equal on every execution
(`q_1` is `N` independent coins; `q_{2,u} = z_u ⊕ [t = u]`); answer bits likewise (§4.3). (3) No removable gate
or read (§4.1–4.4). (4) No static duplicate read: two read nodes `ρ_k`, `ρ_{k'}` (`k < k'`) can address the same block only
if `k' = k + 1`, `b_k = 1` and `b_{k'} = 0`; for the query `q = 0` all addresses are distinct. (5) No error-only subcircuit (errors are zero).

## 6. Native points

`costs.py` declares one native point per grid size: `n0 = 10^k`, `k = 9, …, 24` (the board serves `n = 10^k` by
padding with `n0 = n`, so `S = n`). For example:

| `k` | `N` | `r` | `G_Q` | `W` | `C` | `L` |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 30,518 | 18,944 | 61,486 | 2,000,030,517 | 63,286 | 160,347 |
| 10 | 305,176 | 25,600 | 611,609 | 20,000,305,175 | 337,944 | 710,470 |
| 12 | 30,517,579 | 4,096 | 61,047,121 | 2,000,030,517,578 | 30,550,347 | 61,145,982 |
| 24 | 30,517,578,125,000,000,000 | 32,768 | 61,035,156,261,400,702,300 | ≈ 2.00·10^24 | ≈ 3.05·10^19 | ≈ 6.10·10^19 |

(`S = P = n0` throughout.) No direct sums are nominated. The scored headline is `k = 9`.

## 7. Relation to published work, and what is new

- **Source.** The skeleton is the classical two-server XOR scheme of Chor, Goldreich, Kushilevitz and Sudan
  (*Private Information Retrieval*, FOCS 1995 / J. ACM 1998): one server receives a random subset, the other the
  same subset with the wanted record toggled, each returns the XOR of its selected records, and the client XORs
  the two answers. Applied to 4 KiB records it costs `N` block reads plus `2` gates per stored bit per server (AND
  with the query bit, then XOR).
- **What is new here.** (a) *Telescoping reads.* Instead of masking every record with its query bit, each server
  turns its query into prefix parities and lets read node `k` choose between blocks `k` and `k + 1`; the two
  servers' choices differ exactly on the suffix `k ≥ t`, so their answers telescope to `x_t`. This removes the
  `n0` AND gates of the classical scheme (server work `2n0 + N − 1` instead of about `3n0`), with the same storage
  `S = n0`, the same communication and the same perfect privacy; only `N − 1` one-bit XORs and `r` AND gates
  remain besides the XOR accumulation. (b) A range-aware decoder (§4.1) with exact count `F` and no
  restricted-range redundancy, and a 2-level decoder/mux selector of `3w + 557` client gates (instead of the
  `4w − 3` of XOR plus a full multiplexer tree). (c) Exact circuits and counts for every `n0 > w`.
- **Regime.** This point targets the storage-limited regime `S = n` (the board's `σ = 1` storage budget), where
  hint-free schemes with preprocessing that store more than `n` bits are not admissible; it also gives small
  communication `N + w ≈ 2√(n)` and client work `≈ 2n/w + 3w`.
