# Cube tables up to the storage cap: two-server cube PIR (CGKS d = 3) with chained-table contractions, `C = 6,016` at `W = 0.208n`

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the circuits
> described. `costs.py` evaluates the cost theorem (§5), builds every circuit with the procedures of §4, and checks
> counts and functions on small cases and at the listed shapes (§4.6). The scored point is `n0 = 1024·1024·960 =
> 1,006,632,960 ≥ 10^9` with the compositions returned by `sigma_params(9, "cap")` (`W`-minimal two-size compositions within the storage
> cap `10^14`), served at `n = 10^9` by padding (rules §5.1).

Notation. `w = 32768 = 2^15`. `bitlen(M)` is the number of binary digits of `M ≥ 1`. `[a, b]` is an integer
interval, `⊕` is XOR, `e_u` is a unit vector. A *literal* is a wire or its negation. Negations of internal wires are
absorbed into the truth table of the consuming two-input gate, so **no circuit below contains a standalone NOT
gate**.

## 0. The theorem

**Parameters.**
- `α, β ≥ 1`, with `d1 = 2^α` and `d2 = 2^β`, and `d3 ≥ 2`, such that `w | d1 d3` and `w | d2 d3`. Put
  `n0 = d1 d2 d3`, `D = d1 + d2 + d3`, `N_A = d1 d3 / w` and `N_B = d2 d3 / w`.
- Copy A uses **any** composition `(g^A_0, …, g^A_{K_A−1})` of `d2`, and copy B uses **any** composition
  `(g^B_0, …, g^B_{K_B−1})` of `d1`. Each must be **odd-admissible**: an odd number `K ≥ 3` of parts, every part
  `≥ 1`, and every part `≥ 2` when `K = 3`. In `costs.py` a composition is a run-length list `[(size, count), …]` in part order (every composition has
  one), validated by `check_odd_runs`. (Notation: `K` always counts groups; `G_A,j`, `G_P,j`, `G_Q`, `G_R` are gate
  counts.)
- For a composition `(g_k)`, put `T = 1 + Σ_k (2^{g_k} − 1)` and `m = Σ_{k odd} g_k` (the parts with odd index).

**Theorem.** For all such parameters, there is a two-server PIR scheme for databases of `n0` bits with **perfect
correctness** and **perfect privacy** (`ε_c = ε_p = 0`). Its circuits have, for each server `j ∈ {1, 2}` (both
servers are identical):

| Quantity | Value |
|---|---|
| `S_j` | `w·(N_A T_A + N_B T_B)` |
| `R_j` | `N_A K_A + N_B K_B` |
| `B_j` | `R_j` (exact worst case) |
| `U_j` | `w·R_j` (exact worst case) |
| `G_A,j` | `w·(N_A (K_A − 1) + N_B (K_B − 1)) + d1 (2 d3 − 1) + d2 (2 d3 − 1) + d3 (2 d1 − 1)` |
| `G_P,j` | `w·(N_A (T_A + m_A − 2) + N_B (T_B + m_B − 2))` |
| `C_q,j`, `C_a,j` | `D`, `D` |

For the client,

    G_Q = F(d1 − 1) + F(d2 − 1) + F(d3 − 1) + D,     G_R = D + RSEL(d1) + RSEL(d2) + RSEL(d3) + 2,

where `F` is the exact recursion `F(1) = 0`, `F(2) = 1`, and for `M ≥ 3` with `κ = ⌊bitlen(M)/2⌋`,
`F(M) = F(2^κ − 1) + F(⌊M/2^κ⌋) + (M + 1) − [M mod 2^κ = 0]` (the gate count of the range decoder of §4.1). For
`d ≥ 2` with `k = bitlen(d − 1)`, `λ = ⌈k/2⌉` and `G = ⌈d/2^λ⌉`,
`RSEL(d) = 2d + 2G − 3 + F(2^λ − 1) − [d mod 2^λ = 1]` (the gate count of the range selector of §4.4). Hence

    W = w R_j + G_A,j,   S = S_j,   C = 2D,   L = G_Q + G_R,   P = S_j + G_P,j.

**Executable form.** `costs.py` computes these as `ct_costs(α, β, d3, runsA, runsB)` and
`point(α, β, d3, runsA, runsB)` for **every** parameter tuple in the range. The inputs are validated: Python
integers, the divisibility conditions, and the composition conditions (`check_odd_runs`). It
builds the circuits with `build_preprocess_batch`, `build_answer` (with `build_marginals`), `build_query` and
`build_reconstruct` for any tuple in the range.

**Listed compositions.** Two families are used for the native points (§6):
- *Uniform:* `odd_composition(d, g)` (`g ≥ 1`) has `K` parts, where `K` is whichever of `⌊d/g⌋` and `⌊d/g⌋ − 1`
  is odd. The first `d − gK` parts have size `g + 1` and the rest have size `g`. (It is used through
  `uniform_runs`, which validates the result with `check_odd_runs`; for `g = 1` it is admissible for `d ≥ 5`, and
  every listed shape has `d ≥ 1024`.)
- *Storage-budget mixes:* `sigma_params(k, σ)` chooses, for each copy, a composition of the form
  `(g+1)^a g^b` (`a` parts of size `g + 1`, then `b` of size `g`, odd-admissible). For `σ ∈ {4, 16, 64}` it uses
  `g ∈ [1, 10]` and the budget `S ≤ σ·10^k`. For `σ = "cap"` it uses `g ∈ [1, 24]` and the storage cap
  `S ≤ max(1000·10^k, 10^14)` of rules §4.3 (`sigma_budget`). The pair minimises `N_A K_A + N_B K_B` (hence `W`)
  subject to the budget. It is found by a two-pointer search over the per-copy Pareto frontiers of `(T, K)`.

**Scored instance: `α = β = 10`, `d3 = 960`, the compositions returned by `sigma_params(9, "cap")`.** These are the
`W`-minimal pair of two-size compositions `(g+1)^a g^b` (`g ≤ 24`) within the storage cap
`S ≤ max(1000n, 10^14) = 10^14` of rules §4.3.
- `d1 = d2 = 1024` and `n0 = 1,006,632,960`. `N_A = N_B = 30` and `D = 3008`.
- Copy A: `17` parts of 20, then `36` parts of 19 (sum 1024). So `K_A = 53`, `T_A = 1 + 17·1,048,575 + 36·524,287 = 36,700,108`, and `m_A = 8·20 + 18·19 = 502` (the
  parts at odd indices).
- Copy B: `4` parts of 21, then `47` parts of 20 (sum 1024). So `K_B = 51`, `T_B = 1 + 4·2,097,151 + 47·1,048,575 = 57,671,630`, and `m_B = 2·21 + 23·20 = 502`.
- `F(1023) = 1120`, `F(959) = 1054`, `RSEL(1024) = 2157`, `RSEL(960) = 2025`.

| | `S` | `R = B` | `U` | `G_A` | `G_P` | `C_q` | `C_a` | `G_Q` | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| each server | 92,771,193,323,520 | 3,120 | 102,236,160 | 106,165,312 | 92,772,176,363,520 | 3,008 | 3,008 | | |
| client | | | | | | | | 6,302 | 9,349 |

    W = 208,401,472    S = 92,771,193,323,520    C = 6,016    L = 15,651    P = 185,543,369,687,040.

Here `R = 30·53 + 30·51 = 3,120`, `G_A = 32768·30·(52 + 50) + 1024·1919 + 1024·1919 + 960·2047 =
100,270,080 + 5,895,232`, `S = 32768·30·(36,700,108 + 57,671,630)`, and `G_P = 32768·30·((36,700,107 + 501) + (57,671,629 + 501))`.
Since `n0 ≥ 10^9`, the point serves `n = 10^9` unchanged (padding conversion, rules §5.1: the index is
zero-extended and the database padded with zeros). `S = 92,771,193,323,520 ≤ 10^14`, so the point respects the storage cap of
rules §4.3.

For comparison, at the same `C` and `L`:
- the `σ = 64` listed point has `W = 511,177,792`;
- the uniform `g = 2` composition (`K = 511` parts `(3, 3, 2, …, 2)`) gives `W = 2,013,262,912` at `S = 3,031,695,360`;
- the plain cube scheme (no tables, `S = n0`) gives `W ≈ 5.0·10^9`.

## 1. The scheme

**Index and cells.** `i ∈ [0, n0 − 1]` arrives on `ℓ = ⌈log₂ n0⌉ = α + β + bitlen(d3 − 1)` wires. The low `α`
wires are `i1 = i mod d1`, the next `β` wires are `i2 = ⌊i/d1⌋ mod d2`, and the rest are
`i3 = ⌊i/(d1 d2)⌋ ∈ [0, d3 − 1]`. All of these are wiring. Every triple ("cell") `(a, b, c) ∈ [0,d1) × [0,d2) ×
[0,d3)` is a valid index `a + d1 b + d1 d2 c`, because `n0 = d1 d2 d3`. The client keeps the `ℓ` index wires
(client state, wiring to the reconstruction circuit).

**Query** (as in the CGKS cube scheme). The client draws `D` fair coins `z = (z^1, z^2, z^3)` and sends
`q_1 = z` and `q_2 = (z^1 ⊕ e_{i1}, z^2 ⊕ e_{i2}, z^3 ⊕ e_{i3})`. Server `j` receives `(s^1, s^2, s^3) = q_j`.

**Answer to compute** (the cube marginals). The server must output `(P^1, P^2, P^3)`, with

    P^1[a] = ⊕_{b,c} s^2_b s^3_c x_{abc},   P^2[b] = ⊕_{a,c} s^1_a s^3_c x_{abc},   P^3[c] = ⊕_{a,b} s^1_a s^2_b x_{abc}.

It obtains them from two **contractions**, `Y[a, c] = ⊕_b s^2_b x_{abc}` and `U[b, c] = ⊕_a s^1_a x_{abc}`:

    P^1[a] = ⊕_c s^3_c Y[a, c],   P^3[c] = ⊕_a s^1_a Y[a, c],   P^2[b] = ⊕_c s^3_c U[b, c].

The contractions are computed by **reads from chained XOR tables**, as follows.

**Planes, batches and slices.**
- Copy A serves `Y`. Its plane is the set of pairs `(a, c)`, numbered `π = a + d1 c ∈ [0, d1 d3)`, and cut into
  `N_A = d1 d3 / w` **batches** of `w` consecutive pairs. Batch `γ`, position `p ∈ [0, w)` is the pair
  `π = γ w + p`. For `u ∈ [0, d2)`, the **slice** `u` of batch `γ` is the `w`-bit string whose position `p` is
  `x_{a,u,c}`, where `(a, c)` is pair `γ w + p`.
- Copy B serves `U`. Its plane is the set of pairs `(b, c)`, numbered `π = b + d2 c`, cut into
  `N_B = d2 d3 / w` batches. Slice `u ∈ [0, d1)` of batch `γ` has position `p` equal to `x_{u,b,c}`, where
  `(b, c)` is pair `γ w + p`.
- Every database bit occurs exactly once in each copy (as position `p` of one slice of one batch).

**Chained tables of a batch.** Fix a copy, with odd-admissible composition `(g_0, …, g_{K−1})` (odd `K ≥ 3`, parts `≥ 1`, parts `≥ 2` if
`K = 3`)
of the number of slices `d` (`d2` for copy A, `d1` for copy B).
- Put `s_k = g_0 + ⋯ + g_{k−1}`. **Group** `k` is the set of slices `s_k, …, s_k + g_k − 1`.
- For a batch with slices `x_0, …, x_{d−1}`, define `P_k = ⊕_{u < s_k} x_u` and
  `L_k(o) = ⊕_{j : bit j of o} x_{s_k + j}` for `o ∈ [0, 2^{g_k})`.
- The **shift** is `Ysh = ⊕_{k odd} ⊕_{u ∈ group k} x_u`, the XOR of the slices of the odd-index groups.
- Table `k` occupies the `2^{g_k}` consecutive blocks `b_k, …, b_k + 2^{g_k} − 1` of the batch region, where
  `b_0 = 0` and `b_{k+1} = b_k + 2^{g_k} − 1`. Block `b_k + o` holds

      T_k[o] = Ysh ⊕ P_k ⊕ L_k(o).

- Consecutive tables share one block: `T_k[2^{g_k} − 1] = Ysh ⊕ P_{k+1} = T_{k+1}[0]`. A batch region therefore has
  `b_{K−1} + 2^{g_{K−1}} = T` blocks.

**Layout of `DS_j`** (both servers identical): copy A's `N_A` batch regions (batch `γ` at blocks
`γ T_A, …, γ T_A + T_A − 1`), then copy B's `N_B` batch regions (batch `γ` at blocks
`N_A T_A + γ T_B + (0, …, T_B − 1)`). All blocks are full, so `S_j = w (N_A T_A + N_B T_B)`.

**Preprocessing.** Compute the tables (§4.3).

**Answer.**
- *Copy A, batch `γ`.* For each group `k`, a read node has constant base `γ T_A + b_k` and offset the `g_k`
  query wires `(s^2_{s_k}, …, s^2_{s_k + g_k − 1})` (unsigned, least significant bit first). It reads
  `T_k[o_k]` with `o_k = Σ_j s^2_{s_k + j} 2^j`. The address lies in `[γ T_A + b_k, γ T_A + b_k + 2^{g_k} − 1]`,
  inside the batch region. Per position `p`, an XOR chain of the `K_A` read wires gives `Y[a, c]` for pair
  `(a, c) = γ w + p` (Lemma 1).
- *Copy B, batch `γ`.* The same with base `N_A T_A + γ T_B + b_k` and offsets from `s^1`. This gives
  `U[b, c]`.
- *Marginals.* `P^1[a] = ⊕_c (s^3_c ∧ Y[a, c])`, `P^2[b] = ⊕_c (s^3_c ∧ U[b, c])` and
  `P^3[c] = ⊕_a (s^1_a ∧ Y[a, c])`, each a left-to-right XOR chain. The outputs are `(P^1, P^2, P^3)`.

**Reconstruction** (as in the cube scheme). `y^m = P^m(q_1) ⊕ P^m(q_2)` for `m = 1, 2, 3` (`D` XORs); output
`y^1[i1] ⊕ y^2[i2] ⊕ y^3[i3]` (three range selectors and 2 XORs).

## 2. Correctness

**Lemma 1 (chain sum).** For every batch and every offsets `o_0, …, o_{K−1}`,
`⊕_k T_k[o_k] = ⊕_k L_k(o_k)`. Consequently the copy-A chain at pair `(a, c)` outputs
`⊕_k ⊕_{j : bit j of o_k} x_{a, s_k + j, c} = ⊕_b s^2_b x_{abc} = Y[a, c]`, and the copy-B chain outputs
`U[b, c]`.

*Proof.* `⊕_k T_k[o_k] = K·Ysh ⊕ ⊕_k P_k ⊕ ⊕_k L_k(o_k)`. `K` is odd, so `K·Ysh = Ysh`. A slice `u` in group `h`
occurs in `P_k` exactly for `k > h`, that is `K − 1 − h` times. Since `K − 1` is even, this count is odd iff `h` is
odd. So `⊕_k P_k = Ysh`, and the two copies of `Ysh` cancel. With `o_k` given by the query bits, `L_k(o_k)`
selects exactly the slices `u` of group `k` with `s_u = 1`. ∎

Hence `P^1, P^2, P^3` computed by the circuit equal the cube marginals:
`⊕_c s^3_c Y[a, c] = ⊕_{b,c} s^2_b s^3_c x_{abc}`, and likewise for the others. The rest is the CGKS argument.
For sets `A, B, C`, let `X(A, B, C) = ⊕_{(a,b,c) ∈ A×B×C} x_{abc}`; write `S_m = z^m` (as a set) and
`S_m' = S_m △ {i_m}`.

**Lemma A (eight-term identity).** `⊕_{σ ∈ {0,1}^3} X(S_1 △ σ_1{i1}, S_2 △ σ_2{i2}, S_3 △ σ_3{i3}) = x_i`.

*Proof.* Cell `(a, b, c)` is counted once for each `σ` with `a ∈ S_1 △ σ_1{i1}`, `b ∈ S_2 △ σ_2{i2}` and
`c ∈ S_3 △ σ_3{i3}`, and this count factorises over the coordinates. For a coordinate with `a ≠ i1`, membership
does not depend on `σ_1`, so 0 or 2 values of `σ_1` qualify. For `a = i1`, exactly one value qualifies. So the
count is odd iff `(a, b, c) = (i1, i2, i3)`. ∎

**Lemma B.** `X(A △ {u}, B, C) = X(A, B, C) ⊕ ⊕_{(b,c) ∈ B × C} x_{ubc}`, and similarly in the other coordinates.

By Lemma B, the four terms of Lemma A with `σ ∈ {000, 100, 010, 001}` are `X`, `X ⊕ P^1_{(1)}[i1]`,
`X ⊕ P^2_{(1)}[i2]` and `X ⊕ P^3_{(1)}[i3]`, using server 1's answer. The terms with `σ ∈ {111, 011, 101, 110}`
are the same expressions for server 2's answer. Lemma A then gives `y^1[i1] ⊕ y^2[i2] ⊕ y^3[i3] = x_i` for every
database, index and coin vector: `ε_c = 0`.

## 3. Privacy

The servers use no coins. Server `j`'s view is `DS_j` (a function of `x`) and `q_j`. `q_1 = z` is uniform, and for
fixed `i` the map `z ↦ z ⊕ (e_{i1}, e_{i2}, e_{i3})` is a bijection, so `q_2` is uniform. Each server's view has
the same distribution for every two indices: `ε_p = 0`.

## 4. Circuits and exact counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free. No circuit
below contains a gate with a constant input, two equal inputs, or a standalone NOT. Distinct gates have distinct
(truth table, input pair). Every gate feeds an output.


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

Mechanically, mode `client_test` (§4.6) checks `RDEC(M)` on its own: count `= F(M)` for every `M < 3000`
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
fields, because every triple `(i1, i2, i3)` is a valid index), so they never coincide
except through constants, which Lemma 2b excludes.


### 4.3 Server: preprocessing and answer

Throughout this section, fix one copy (A or B), its odd-admissible composition `(g_0, …, g_{K−1})` (odd `K ≥ 3`, parts `≥ 1`, parts `≥ 2` if `K = 3`)
of `d` slices, and its `N_b` batches.

**Preprocessing: `G_P,j = w·Σ_copies N_b ((T − 1) + (m − 1))`.** The preprocessing circuit of a batch is the
disjoint union of `w` identical per-position circuits. At position `p`, the inputs are the `d` slice bits
`x_0, …, x_{d−1}` (database bits, by wiring per §1):
1. `Ysh`: a left-to-right XOR chain over the `m` slices of the odd-index groups, in increasing order (`m − 1`
   XORs; `m ≥ 2` because group 1 has `≥ 2` slices when `K = 3`, and groups 1 and 3 exist when `K ≥ 5`).
2. `T_0[0] := Ysh` (the same wire).
3. For `k = 0, …, K − 1` and `o = 1, …, 2^{g_k} − 1`: `T_k[o] := T_k[o − 2^j] ⊕ x_{s_k + j}`, where `j` is the top
   bit of `o` (1 XOR each, `T − 1` in total). For `k ≥ 1`, `T_k[0]` is the wire `T_{k−1}[2^{g_{k−1}} − 1]`; it is
   the shared block, stored once.
4. The `T` stored bits of the position are `T_0[0]` and the `T − 1` wires of step 3, in block order.

By induction on `o`, `T_k[o] = Ysh ⊕ P_k ⊕ L_k(o)`. The base `T_k[0] = Ysh ⊕ P_k` holds because
`T_{k−1}[top] = Ysh ⊕ P_{k−1} ⊕ (group k−1) = Ysh ⊕ P_k`. Per position: `(T − 1) + (m − 1)` gates. At the scored
instance this is `36,700,107 + 501 = 36,700,608` (copy A) and `57,671,629 + 501 = 57,672,130` (copy B), so
`G_P = 32768·30·(36,700,608 + 57,672,130) = 92,772,176,363,520`.

*Linear forms.* Identify each wire of position `p` with the set of slices it XORs (an XOR-linear form with no
constant). Write `O` for the union of the odd-index groups. For `k ∈ [0, K]`, the **boundary set** is
`B_k = Ysh △ P_k`: group `h < k` is in `B_k` iff `h` is even, and group `h ≥ k` is in `B_k` iff `h` is odd.
- Entry `(k, o)` with `o ∉ {0, 2^{g_k} − 1}` has the form `B_k △ L_k(o)`. Group `k` is **partially** included
  (`L_k(o)` is a non-empty proper subset of group `k`), and every other group is wholly in or out.
- Entries with `o ∈ {0, 2^{g_k} − 1}` are the boundary sets `B_k` and `B_{k+1}`, each a union of whole groups.
- The proper prefixes of the `Ysh` chain are subsets of `O` of size `2, …, m − 1`.

Facts:
- (a) Every entry form has `≥ 2` slices.
  - *Partial forms* (`g_k ≥ 2`). `B_k △ L_k(o)` contains a non-empty part of group `k`, which is `L_k(o)` or its
    complement in the group. It also contains, wholly, group 0 (if `k ≥ 1`) or group 1 (if `k = 0`), since
    `L_k(o)` only touches group `k`.
  - *Boundary sets, `K = 3`* (all parts `≥ 2`). `B_0 ⊇` group 1, and `B_k ⊇` group 0 for `k ≥ 1`.
  - *Boundary sets, `K ≥ 5`* (parts may be 1). Each `B_k` wholly contains two distinct groups:
    - `B_0 ⊇` groups 1 and 3;
    - for `1 ≤ k ≤ K − 2`, `B_k ⊇` group 0 and the odd group among `{k, k+1}`;
    - `B_{K−1}` and `B_K ⊇` groups 0 and 2 (even and `< K − 1`).
- (b) The forms of distinct entries are distinct. Partial forms identify `k` (the unique partial group) and then
  `o`. Boundary sets `B_k ≠ B_{k'}` for `k < k'` (group `k` is in exactly one of them). A partial form is not a
  union of whole groups.
- (c) No entry equals a proper prefix. An entry `(0, o)` with `o ≠ 0` contains a slice of group 0 (even), and
  entries with `k ≥ 1` contain the whole group 0. Prefixes lie in `O` and have distinct sizes. `T_0[0] = Ysh` is
  the chain output itself.

So every gate is a non-constant XOR-linear function of the database with `≥ 2` slices. Gates within a position
have pairwise distinct forms, distinct from the inputs (singletons). A form never equals the complement of another
(their XOR would be the constant 1).
- Wires of another position of the same batch, or of another batch of the same copy, depend on disjoint database
  bits.
- A copy-A form at pair `(a, c)` is a set of bits `x_{a,·,c}`, and a copy-B form at pair `(b, c)` is a set of bits
  `x_{·,b,c}`. These intersect in at most `x_{abc}`, so a copy-A gate (`≥ 2` bits) never equals a copy-B wire.

Hence no preprocessing gate can be replaced by a constant, an input, a negated input, or another wire (or its
negation): the replacement changes some stored bit for some database. Every gate feeds a stored bit (prefixes feed
the chain, which ends at `T_0[0]`; each entry is stored). `costs.py` (`test_preprocess`) builds the per-position
circuits at the eight small shapes and the seven listed shapes of §4.6, including three small shapes with size-1
parts and the `g = 1` listed shape (both copies, first and last batch, positions `0`, `1`
and `w − 1`). It checks the per-position count `(T − 1) + (m − 1)`, the exact form of every stored bit
(`Ysh △ P_k △ L_k(o)`), and the pairwise distinctness of all wire forms.

**Reads: `R_j = N_A K_A + N_B K_B`, `B_j = R_j`, `U_j = w R_j`.**
- Batch `γ` of a copy has `K` read nodes. Read `k` has constant base `base + γT + b_k` and offset the `g_k` query
  wires of group `k` (unsigned, LSB first). Its address lies in the batch's table `k`, inside
  `[0, N_A T_A + N_B T_B)`.
- Reads of different batches or copies address disjoint block ranges. Within a batch, reads `k < k'` meet only if
  `k' = k + 1`, `o_k = top` and `o_{k+1} = 0`. That does not hold on every execution, so there is no static
  duplicate read (rules §5 kind 4).
- With `s = 0` (a valid query: `q_1 = z = 0`), every read addresses its `b_k`, and these are pairwise distinct.
  So `B_j = R_j` exactly (worst case).
- Every wire of every read node feeds a chain XOR (`K ≥ 3`). So in an execution the used positions are `w` times
  the number of distinct blocks read, and `U_j = w R_j` exactly (attained at `s = 0`).
- Every block of every table is addressed on some execution (every offset value occurs), and all its positions
  are used. So no stored bit is unused on every execution (rules §5 kind 1).

**Answer gates: `G_A,j = w(N_A(K_A − 1) + N_B(K_B − 1)) + d1(2d3 − 1) + d2(2d3 − 1) + d3(2d1 − 1)`.**
- *Chains:* per batch and position, a left-to-right XOR chain of the `K` read wires: `K − 1` XORs, giving `Y[a, c]`
  (copy A) or `U[b, c]` (copy B) by Lemma 1.
- *Marginals:*
  - `P^1[a]`: the chain `AND(s^3_0, Y[a,0]) ⊕ AND(s^3_1, Y[a,1]) ⊕ ⋯`, which is `d3` ANDs and `d3 − 1` XORs;
  - `P^2[b]`: the same with `U[b, ·]`;
  - `P^3[c]`: `AND(s^1_0, Y[0,c]) ⊕ ⋯`, which is `d1` ANDs and `d1 − 1` XORs.

  Total `d1(2d3 − 1) + d2(2d3 − 1) + d3(2d1 − 1)`. The AND gates `s^3_c ∧ Y[a,c]` (into `P^1`) and
  `s^1_a ∧ Y[a,c]` (into `P^3`) are distinct gates.

*No removable answer gate.* Every query vector is a valid query (`q_1 = z` is uniform on `{0,1}^D`), and every
database is valid, so a gate is removable only if its replacement agrees with it as a function of
`(s, x) ∈ {0,1}^D × {0,1}^{n0}`. Distinct algebraic normal forms (ANF, polynomials over GF(2)) are distinct
functions. The ANFs, with `x` the database bits:
- Copy-A read `k` at pair `(a, c)`:
  `ρ_k = (Ysh ⊕ P_k)(x_{a,·,c}) ⊕ ⊕_{u ∈ group k} s^2_u x_{a,u,c}`.
  Its quadratic monomials `s^2_u x_{a,u,c}` are those of group `k`. Copy-B reads likewise have `s^1_u x_{u,b,c}`.
- Chain gate `c_m = ρ_0 ⊕ ⋯ ⊕ ρ_m` (`m ≥ 1`). Its quadratic part is the monomials of groups `0..m`, in particular
  `s^2_0 x_{a,0,c}` (copy A) or `s^1_0 x_{0,b,c}` (copy B).
- Marginal gates are **cubic**:
  - `P^1` gates have monomials `s^3_{c'} s^2_b x_{a b c'}`, namely all `b` and `c' ≤` the gate's index;
  - `P^3` gates have `s^1_{a'} s^2_b x_{a' b c}`;
  - `P^2` gates have `s^3_{c'} s^1_a x_{a b c'}`;
  - an AND gate has the monomials of its single term.
- Query wires (degree 1) and constants.

*Chain gates, copy A.* Take `c_m` at copy-A pair `(a, c)`. Its descendants are the later chain gates of the pair,
`Y[a, c]`, the two AND gates on `Y[a, c]`, and the suffixes (from index `c`, resp. `a`) of the chains `P^1[a]` and
`P^3[c]`. Let `ω` be any non-descendant wire, and substitute `s^3_c = 1` (this does not change `c_m`). The key
monomial is `μ = s^2_0 x_{a,0,c}`, which `c_m` contains.
- If `ω` is a read or chain wire of the same pair: `c_m ⊕ c_{m'}` is a non-empty XOR of reads with disjoint
  non-empty quadratic parts; `c_m ⊕ ρ_k` contains `μ` for `k ≠ 0`, and for `k = 0` it is `ρ_1 ⊕ ⋯ ⊕ ρ_m`. Neither
  involves `s^3`, so both stay non-zero after the substitution.
- Otherwise, `ω|_{s^3_c = 1}` does not contain `μ`. Before substitution, a wire can produce `μ` only if its ANF
  contains `μ` or `s^3_c μ`. Copy-A reads and chain gates of other pairs use other database bits. Copy-B wires
  carry only `s^1·x` monomials. `P^1` gates contain `s^3_{c'} s^2_b x_{a' b c'}`, so `s^3_c μ` occurs only in the
  `P^1[a]` chain from index `c` on, which is a descendant. `P^3` gates `s^1_{a'} s^2_b x_{a' b c'}` and `P^2` gates
  `s^3_{c'} s^1_{a'} x_{a' b c'}` keep a factor `s^1` after the substitution.

  So `c_m ⊕ ω|_{s^3_c = 1}` contains `μ` and is non-zero.

*Chain gates, copy B.* Take `c_m` at copy-B pair `(b, c)`, with key monomial `ν = s^1_0 x_{0,b,c}`. Its descendants
are the later chain gates, `U[b, c]`, `AND(s^3_c, U[b, c])` and the suffix of `P^2[b]` from index `c`. Substitute
only `s^3_c = 1`. Reads and chain gates of the same pair are handled as above. Other wires:
- copy-A reads and chains carry `s^2·x` monomials;
- `P^1` gates become `s^2_b x_{a b c}` (no `s^1`);
- `P^3` gates `s^1_{a'} s^2_b x_{a' b c}` keep the factor `s^2_b` (they are cubic and do not involve `s^3`);
- `P^2` gates before index `c` involve only `s^3_{c'}` with `c' < c` and stay cubic, and `P^2[b']` for `b' ≠ b`
  use other database bits.

So `c_m ⊕ ω|_{s^3_c = 1}` contains `ν` and is non-zero.

*The change reaches an output.* In both cases there is an execution with `s^3_c = 1` on which the replacement
differs from `c_m`. Constants and negations are covered as well, because `c_m ⊕ ω ⊕ 1` has a constant term. On that
execution the chain output `Y[a, c]` (resp. `U[b, c]`) flips, since the chain XORs `c_m` with reads that do not
depend on it. Then `AND(s^3_c, ·)` flips. `P^1[a]` (resp. `P^2[b]`) XORs that term with terms independent of it, so
it flips.

*Marginal gates.* The three families use distinct pairs of query variables: `(s^3, s^2)`, `(s^1, s^2)` and
`(s^3, s^1)`. Within a family, the monomial set determines the gate (the chain and the prefix length). So the
marginal gates' ANFs are pairwise distinct and cubic. They differ from the chain gates (degree 2), reads, query
wires and constants, and from the negation of each (constant term). Each AND feeds only its chain, and each chain
XORs its gates with terms that do not depend on them, so a change at a marginal gate flips an output.

Mechanically, `costs.py` builds the answer circuit at four small shapes of §4.6 (`test_answer`): the first three
and the first shape with size-1 parts. These include non-uniform pairs of compositions.
- It checks `G_A` and `R` against the closed forms.
- It evaluates the circuit on random databases, with `s = 0`, all-ones and random queries, against `(P^1, P^2,
  P^3)` of §1. It checks all read addresses (in range), the distinct-block count (`= R` at `s = 0`), and the
  protocol identity of §2 on random executions.
- `test_chain_scan` works on one position of one batch, at all eight small shapes, both copies.
  - It checks the chain function: output `= ⊕_u s_u x_u`. The check is **exhaustive** (every query of the contracted
    coordinate and every database on that pair's slices, with stored values from the layout) when `d = 8`, and uses
    20,000 random such executions when `d = 16`.
  - It replaces each chain gate by `0`, `1`, and every read, query and earlier-chain wire and their negations,
    over the same real executions. The chain output changes for every replacement.
- `test_marginal_scan` evaluates the marginal circuit over 1,024 random real executions. It checks all three
  output vectors `P^1, P^2, P^3` against the definition, and that no gate's column equals a constant, another wire,
  or a negation of either.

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

`costs.py` checks the count for every `d ≤ 1100` and `d ∈ {960, 1024}`, the function on every `v` for `y = 0` and every unit vector `y`
for `d ≤ 300` and `d ∈ {960, 1024}`, and an exhaustive replacement scan over every `y ∈ {0,1}^d` and every valid `v`
for `d ≤ 12` (covering `G = 1`, odd list lengths in the mux tree, and `e = 1`: `d = 5, 9`).

### 4.5 Reconstruction: `G_R = D + RSEL(d1) + RSEL(d2) + RSEL(d3) + 2`

`y^m_u = P^m_{(1)}[u] ⊕ P^m_{(2)}[u]`: `D` XORs. `o_m = RSEL(d_m)(y^m, i_m)` on the field wires of `i_m`
(`k = bitlen(d_m − 1)` wires as required). Output `(o_1 ⊕ o_2) ⊕ o_3`: 2 XORs. Every field takes every value of its
range on valid indices (§4.2), so each selector is used on its full valid domain.

*No removable gate — over real executions only.* The reconstruction's inputs are the two answers actually produced
by the servers (and the index); by Lemma 1 these are the cube marginals `(P^1, P^2, P^3)` of §1, so the separating executions must be protocol executions `(x, i, z)`. Three
families suffice (`S_m = z^m`, `S_m' = S_m △ {i_m}`; every cell exists since `n0 = d1 d2 d3`):
- *Selector families:* `i = (v, 0, 0)`, `z^1 = e_v`, `z^2 = z^3 = 0`. Then `S_1' = ∅` and `S_2' = S_3' = {0}`, so
  `y^1[a] = x_{a,0,0}` for every `a` and `y^2 = y^3 = 0`. Hence selector 1 sees an arbitrary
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

At the scored instance: `3008 + 2157 + 2157 + 2025 + 2 = 9349`.


### 4.6 Cost script and tests (rules §8.5)

`costs.py` builds every circuit with the procedures `rdec`, `build_query`, `build_rsel`, `build_reconstruct`,
`build_preprocess_batch`, `build_answer` and `build_marginals` (pseudocode = §4.1–4.5; the same code path at every
parameter). The gate builder absorbs negations into truth tables and merges identical gates. Counts are of gates
(and read nodes) reachable from the outputs.

The client procedures are those of the general cube construction (any `n0 > 2^{α+β}`, where `d3 = ⌈n0/2^{α+β}⌉`).
Here `n0 = d1 d2 d3` exactly. The client sees only the two answers `(P^1, P^2, P^3)`, which are the same functions
of `(x, q)` as in the cube scheme with every cell present (Lemma 1). The client tests therefore run on 21 cube
instances `(n0, α, β)` (`α + β ≤ 5`, `d3 ∈ {2, 3, 7}`). These include the exact products `n0 = 8, 12, 24, 32` as
well as general `n0`. The client circuits depend only on `(d1, d2, d3)` (and the index-field widths). An execution at
`n0 < d1 d2 d3` is an execution of the product instance `d1 d2 d3` with zero database bits beyond `n0` and an index
`i < n0`. So those executions are a subset of the product instance's valid executions, and every separation they
exhibit is a valid one.

- `{"mode": "client_test", "k": 9}` (about 29 s, 129 MB peak): items 1–3 below.
- `{"mode": "reconstruct_test", "k": 9}` (about 25 s, 180 MB peak): items 4–5 below. It also prints the listed points
  at `10^k` as checker records, in the order of `listed_params` (uniform `g1` to `g4`, then `s4`, `s16`, `s64`, `cap`), like mode `size`; `headline_scores` is the
  `cap` point (`HEADLINE_LABEL`).

The items:
  1. **Decoder** `RDEC(M)` alone:
     - count `= F(M)` for `M < 3000` and every listed decoder size `≤ 5·10^5`;
     - function on every valid input for `M ≤ 1100`;
     - exhaustive replacement scan for `M ≤ 130`.
  2. **Query**:
     - count `= G_Q` on 26 instances;
     - on every valid index and every coin vector, `q_1 = z` and `q_2 = z ⊕ (e_{i1}, e_{i2}, e_{i3})`;
     - exhaustive single-gate replacement scan where `n0·2^D ≤ 3·10^5`.
  3. **Range selector**:
     - count `= RSEL(d)` for `d = 2..1100`, `960` and `1024`;
     - function on every `v` for `y = 0` and every unit `y`, for `d ≤ 300` and `d ∈ {960, 1024}`;
     - exhaustive scan for `d ≤ 12`.
  4. **Reconstruction**:
     - count `= G_R`;
     - function check and replacement scan over real protocol executions (§4.5): exhaustive when
       `2^{n0}·n0·2^D ≤ 6·10^5`, otherwise 20,000 random executions.
  5. **Listed counts**:
     - the full query and reconstruction circuits of the scored instance are built and counted (6,302 and 9,349);
     - at every listed point, `G_A`, `R`, `S`, `G_P`, `B`, `U`, `C_q`, `C_a` are recomputed term by term (per
       copy: the composition checked odd-admissible, then tables, chains and marginal chains) and compared
       with `ct_costs`;
     - every storage-budget listed point respects its budget (`S ≤ σ·10^k`, or the storage cap for `cap`), and
       at `10^9` the two-pointer optimum equals an exhaustive search over all pairs of two-size odd-admissible
       compositions `(g+1)^a g^b` with `g ∈ [1, 10]` (`g ∈ [1, 24]` for `cap`).
- `{"mode": "server_test", "k": 9}` (about 33 s, 304 MB peak):
  - `test_preprocess` (§4.3) at the eight small shapes and at the seven listed shapes of `10^9` (uniform `g = 1,
    2, 3, 4` and storage-budget `σ = 4, 16, 64`). The `cap` compositions (parts of 12 to 21) use the same per-table
    procedure as every other part size. Their tables, `2^g − 1` blocks per part, are too large to build in the
    sandbox, so their counts are checked term by term (`test_listed_counts`).

    The small shapes `(α, β, d3; copy A; copy B)` are:
    - `(3, 3, 4096; 3,3,2; 3,3,2)`;
    - `(3, 4, 4096; 3,3,2,2,2,2,2; 3,3,2)`;
    - `(3, 3, 4096; 2,4,2; 2,2,4)`;
    - `(4, 4, 2048; 4,3,3,3,3; 4,3,3,3,3)`;
    - `(4, 4, 2048; 6,2,2,2,4; 5,2,3,2,4)`;
    - `(3, 3, 4096; 1,1,2,2,2; 1,1,1,1,1,1,2)`;
    - `(3, 3, 4096; 2,1,1,1,1,1,1; 1,2,1,3,1)`;
    - `(4, 4, 2048; 2,1×14; 1,1,1,4,1×9)`.

    These have `K ∈ {3, 5, 7, 13, 15}`, parts 1 to 6 (size-1 parts only with `K ≥ 5`), large parts first, last and
    in the middle, and copies with different compositions;
  - `test_answer`, `test_chain_scan` and `test_marginal_scan` (§4.3).
- `{"mode": "size", "k": K}` prints the listed points at `10^K` (uniform `g = 1, 2, 3, 4`, then `σ = 4, 16, 64`, then the cap) as checker
  records.
- `small_case_test()` (the Python function) runs both client modes.

## 5. The cost theorem

Collecting §4 gives, for each server:
- `S_j = w(N_A T_A + N_B T_B)`;
- `R_j = B_j = N_A K_A + N_B K_B` and `U_j = w R_j`;
- `G_A,j = w(N_A(K_A − 1) + N_B(K_B − 1)) + d1(2d3 − 1) + d2(2d3 − 1) + d3(2d1 − 1)`;
- `G_P,j = w(N_A(T_A + m_A − 2) + N_B(T_B + m_B − 2))`;
- `C_q,j = C_a,j = D`.

The client has `G_Q = F(d1−1) + F(d2−1) + F(d3−1) + D` and `G_R = D + RSEL(d1) + RSEL(d2) + RSEL(d3) + 2`. Both
servers are identical. The values are exact (not bounds) for every parameter in the range, with perfect
correctness and privacy. `costs.py` evaluates exactly these expressions (`ct_costs`, `point`, `F`, `RSEL`,
`GQ_formula`, `GR_formula`).

**No padding (rules §5).**
1. Every stored bit is read and used on some execution (§4.3). There are no gaps: every block is full.
2. Every query bit is used:
   - `s^1` in copy-B offsets and in `P^3`;
   - `s^2` in copy-A offsets;
   - `s^3` in `P^1` and `P^2`.

   Query bits are coins or `z ⊕ [i_m = u]`, never equal on every execution. Answer bits are pairwise distinct
   non-constant cubic functions, and each is used by the client.
3. No removable gate (§4.1–4.5).
4. No static duplicate read (§4.3).
5. No error-only subcircuit.

## 6. Native points

The listed native points are exactly the 128 points returned by `costs.native_points()`. For each `k = 9..24`,
`costs.listed_params(k)` gives the uniform compositions `g_A = g_B = g ∈ {1, 2, 3, 4}` (labels `g1` to `g4`) and the
storage-budget pairs of `sigma_params(k, σ)` for `σ = 4, 16, 64` and `σ = "cap"` (labels `s4`, `s16`, `s64`, `cap`). The shape comes from `costs.shape_for(k)`:
- `α = β = round(k·log₂10 / 3)`, capped at 15;
- `d3` is the least multiple of `step = 2^{15 − α}` (`step = 1` at `α = 15`) with `n0 ≥ 10^k`, and at least `2·step`.

All points are in the theorem's range, and `test_listed_counts` recomputes each one term by term. Selected rows:

| `k` | label | `(α, β, d3)` | `W` | `S` | `C` | `L` | `P` |
|---:|---|---|---:|---:|---:|---:|---:|
| 9 | g1 | (10, 10, 960) | 4,026,528,832 | 2,017,198,080 | 6,016 | 15,651 | 5,035,130,880 |
| 9 | g2 | (10, 10, 960) | 2,013,262,912 | 3,031,695,360 | 6,016 | 15,651 | 7,064,125,440 |
| 9 | g3 | (10, 10, 960) | 1,344,795,712 | 4,710,727,680 | 6,016 | 15,651 | 10,420,224,000 |
| 9 | g4 | (10, 10, 960) | 1,006,629,952 | 7,648,051,200 | 6,016 | 15,651 | 16,294,871,040 |
| 9 | s4 | (10, 10, 960) | 1,627,911,232 | 3,995,074,560 | 6,016 | 15,651 | 8,990,883,840 |
| 9 | s16 | (10, 10, 960) | 754,971,712 | 15,984,230,400 | 6,016 | 15,651 | 32,965,263,360 |
| 9 | s64 | (10, 10, 960) | 511,177,792 | 62,662,901,760 | 6,016 | 15,651 | 126,320,640,000 |
| 10 | g2 | (11, 11, 2400) | 20,132,652,704 | 30,257,971,200 | 12,992 | 33,356 | 70,552,780,800 |
| 10 | s16 | (11, 11, 2400) | 7,530,079,904 | 159,832,473,600 | 12,992 | 33,356 | 329,682,124,800 |
| 12 | g2 | (13, 13, 14904) | 2,000,380,986,824 | 3,002,036,649,984 | 62,576 | 158,235 | 7,003,531,247,616 |
| 12 | s16 | (13, 13, 14904) | 745,259,107,784 | 15,974,722,437,120 | 62,576 | 158,235 | 32,948,414,447,616 |
| 9 | cap | (10, 10, 960) | 208,401,472 | 92,771,193,323,520 | 6,016 | 15,651 | 185,543,369,687,040 |
| 10 | cap | (11, 11, 2400) | 2,516,575,904 | 92,125,809,868,800 | 12,992 | 33,356 | 184,261,587,763,200 |
| 11 | cap | (12, 12, 5968) | 32,071,731,376 | 99,910,234,144,768 | 28,320 | 72,046 | 199,920,203,595,776 |
| 12 | cap | (13, 13, 14904) | 319,885,116,872 | 998,030,673,838,080 | 62,576 | 158,235 | 1,997,059,584,688,128 |
| 16 | cap | (15, 15, 9313226) | 3,194,580,155,819,062 | 9,978,404,202,639,654,912 | 18,757,524 | 46,911,366 | 19,966,803,522,739,240,960 |

The scored headline is `k = 9`, label `cap`. Mode `size` prints any `k`.

## 7. Relation to published work, and what is new

- **Source.** The query and reconstruction are the two-server cube scheme of Chor, Goldreich, Kushilevitz and
  Sudan (FOCS 1995 / J. ACM 1998), as in my earlier cube submission. The server's own bit `X(S_1, S_2, S_3)` is
  omitted, because it cancels.
- **What is new: the server.**
  - A direct cube server reads all `n0` bits and spends about `4n0` gates. Here the two contractions `Y` and `U`
    are instead **reads of precomputed chained XOR tables**, one table per group of `g` coordinates of `s^2`
    (resp. `s^1`), addressed by those query bits.
  - The shift `Ysh` (XOR of the odd-index groups) with an odd number of groups makes the stored values of the
    chain telescope: `⊕_k (Ysh ⊕ P_k) = 0` (Lemma 1).
  - Consecutive tables share a block, which removes one block per table.
  - The marginals cost only `≈ 2(d1 + d2)d3 + 2d1d3` gates, a lower-order term.
  - Since `w R_j ≈ 2n0/g` and the chains cost `≈ 2n0/g` gates, server work is `W ≈ 4n0/g` (`≈ 2n0` at `g = 2`)
    instead of `≈ 5n0`. Storage is `≈ 2n0(2^g − 1)/g`.
  - Communication and client work are those of the cube (`≈ 6n^{1/3}`, and `≈ 15.7k` gates at `10^9`).
- **Mixed table sizes.** The theorem holds for any odd-admissible composition, so the two copies can use
  different, mixed group sizes. Under a storage budget, this fills the gaps between the uniform points.
- **Up to the storage cap (this submission).** The listing adds, at every grid size, the `W`-minimal pair within
  the storage cap of rules §4.3. At `10^9` the cap is `10^14 = 10^5·n`, which allows groups of about 20
  coordinates: `W = 208,401,472` at `C = 6,016`, against `511,177,792` for the `σ = 64` point. For `k ≥ 11` the cap
  is `1000n`, which allows groups of 12–13: `W ≈ 0.32n` (was `0.50n` within `64n`).
- **Regime.** At `n = 10^9`, all with `C = 6,016` and `L = 15,651`:
  - `W ≈ 4.0·10^9` at `S ≈ 2.02n` (uniform `g = 1`: one group of 2 and 1,022 groups of 1 per copy);
  - `W ≈ 2.0·10^9` at `S ≈ 3n` (uniform `g = 2`);
  - `W ≈ 1.63·10^9` within `S ≤ 4n`;
  - `W ≈ 0.75·10^9` within `S ≤ 16n`;
  - `W ≈ 0.51·10^9` within `S ≤ 64n`;
  - `W ≈ 0.208·10^9` within the storage cap `S ≤ 10^14` (label `cap`, the headline: groups of 19 to 21, so
    `W·C ≈ 1.25·10^12` and `W·L ≈ 3.3·10^12`).

  The plain cube scheme gives `W ≈ 5.0·10^9` at the same `C`.
