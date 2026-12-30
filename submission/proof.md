# Finite differences up to degree 7, ⊕ split download: `(18, 7)` at `n = 10^9` (`W = 32.4M`, `S = 8.6n`), and `W` halved at `σ = 16` from `n = 10^11`

> Written against `rules.md` revision 6.4, sections 2 to 8. Every cost below is exact for the circuits described.
> This submission proves two cost theorems and nominates direct sums of their points.
> - **Part A** (sections 0–7): the two-server finite-difference scheme with a cheaper client, listed at 30 points.
>   These now include degree `D = 7` at `m = 14, …, 25`, with structural query checks that scale to
>   `C(m, D) ≈ 5·10^5` (§4.2).
> - **Part B**: the split-download scheme, listed at 32 points.
> - **Part C**: nominated finite-difference ⊕ split-download sums.
>
> **Scored candidate at `n = 10^9`.** The listed point `(m, D) = (18, 7)`, padded (rules §5.1), with
> `W = 32,374,802`, `S = 8,589,934,592`, `C = 32,374,802`, `L = 97,380,931`, `P = 54,267,871,232`.
>
> `costs.py` evaluates both cost theorems and builds every circuit with the procedures described. It checks counts,
> functions and replacement scans on small cases, and counts and structural no-padding checks at every listed point
> (§4.7, B.4–B.6).

Notation. `w = 32768 = 2^15`. `C(a, b)` is a binomial coefficient. `V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m−1}`.
For `U ⊆ [m]`, `1_U ∈ {0,1}^m` is its indicator vector, and `int(y) = Σ_p y_p 2^p`. Arithmetic on bits is over
`F₂`; `⊕` is XOR. `bitlen(M)` is the number of binary digits of `M ≥ 1`, and `[P]` is 1 if `P` holds, else 0.

# Part A. Finite differences

## 0. The theorem

**Range.** Integers `m`, `D` with `D` odd and `3 ≤ D ≤ m/2`. Put `r = (D − 1)/2`, `C = C(m, D)` and
`n0 = w·C`.

**Theorem.** For every such `(m, D)` the two-server finite-difference scheme of §1 is perfectly correct and
perfectly private. Both servers are identical, and each has:

| quantity | value |
|---|---|
| `S_j` | `w·2^m` |
| `R_j = B_j` | `V(m, r)` |
| `U_j` | `w·V(m, r)` |
| `G_A,j` | `m` |
| `G_P,j` | `w·Z(m, D)` |
| `C_q,j` | `m` |
| `C_a,j` | `w·V(m, r)` |

The client counts are

    G_Q = F(C − 1) + D·C,
    G_R = Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + RSEL(w).

Here:
- `F` is the range-decoder count of §4.1;
- `RSEL(w) = 66,093` is the range-selector count of §4.5;
- `Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..D} C(m − p − 1, t − 1) · Σ_{a ≥ D−t+1} C(p, a)` (§4.3).

Hence

    W = w·V(m, r) + m,   S = w·2^m,   C = m + w·V(m, r),   L = G_Q + G_R,   P = w·2^m + w·Z(m, D).

**Executable form.** `costs.py` computes these as `fd_costs(m, D)` and `point(m, D)` for every pair of Python
integers in the range (the inputs are validated: `type is int`, `D` odd, `3 ≤ D ≤ m/2`). It builds the circuits
with `build_query`, `build_preprocess`, `build_answer` and `build_reconstruct` for any such pair, and for any block
width `w` that is a power of two (`w = 32768` in the theorem; the small-case tests also use `w ∈ {2, 4}`).

**Listed native points** (§6): 30 pairs, namely
- `(m, 3)` for `m ∈ {7, 8, 11, 12, 13, 14}`;
- `(m, 5)` for `m = 10, …, 20`;
- `(23, 5)`;
- `(m, 7)` for `m = 14, …, 25`.

They serve every grid size by copies (rules §5.2). At each grid size `costs.py` also nominates at most four direct
sums of finite-difference points (rules §5.3, `nominations(k)`). They are chosen by the stated search for the
storage budgets `σ = 4, 16, 64` and for the storage cap `max(1000n, 10^14)` of rules §4.3. Part C adds two
finite-difference ⊕ split-download sums.

**Scored candidate at `n = 10^9`: the listed point `(18, 7)`.** `C(18, 7) = 31,824` and
`n0 = 32768·31,824 = 1,042,808,832 ≥ 10^9`, so the point is used by padding (rules §5.1). Here `r = 3`,
`V(18, 3) = 988`, `C(18, 2) + C(18, 3) = 969`, `Z(18, 7) = 1,393,980` and `F(31,823) = 32,285`:
- `G_Q = 32,285 + 7·31,824 = 255,053`;
- `G_R = 969 + w·(3·988 − 2) + 66,093 = 97,125,878`;
- `S = w·2^18 = 8,589,934,592`;
- `W = C = 988w + 18 = 32,374,802`;
- `P = w·2^18 + w·1,393,980 = 54,267,871,232`.

    W = 32,374,802    S = 8,589,934,592    C = 32,374,802    L = 97,380,931    P = 54,267,871,232.

Among my earlier points at `n = 10^9`:
- the `σ = 4` sum has `W = 193,335,029` at `S = 4.0n`;
- `(16, 5)` × 7 copies has `W = 31,424,624` at `S = 15.0n`.

`(18, 7)` gives `W` within 3% of the latter at 57% of its storage.

**The point `(23, 5)` at `n = 10^9`** (the scored candidate of my submission `bfb169bd`). It has `n0 = 1,102,610,432 ≥ 10^9` and is used by padding (rules §5.1):
`W = C = 9,076,759`, `S = 274,877,906,944`, `L = 27,433,385`, `P = 1,641,968,041,984`. The challenge's starter
theorem has the same `W`, `S`, `C` and `P` at this point, with `L = 36,308,680`.

## 1. The scheme

This is the two-server finite-difference construction of the challenge's starter theorem (attributed there to
Henzinger–Ragavan): odd degree `D`, one 4 KiB record per evaluation point. Here it is written from scratch for
small `m`, with its own query and reconstruction circuits.

**Index.** `i ∈ [n0]` arrives on `ℓ = ⌈log₂ n0⌉ = 15 + bitlen(C − 1)` wires. The low 15 bits are the copy number
`c = i mod w`, and the others are the rank `s = ⌊i/w⌋ ∈ [C]`; both are wiring. Rank `s` names the `s`-th `D`-subset
`S ⊆ [m]` in colex order: `S = {c_1 < … < c_D}` with `s = Σ_{t=1..D} C(c_t, t)`.

**Polynomials.** Copy `c ∈ [w]` has one coefficient `a^c_T = x_{w·rank(T) + c}` per `D`-subset `T`. It defines
`f_c(y) = ⊕_{|T| = D} a^c_T Π_{p ∈ T} y_p` on `y ∈ {0,1}^m`, so `f_c(y) = ⊕_{T ⊆ supp(y), |T| = D} a^c_T`.

**Stored structure (both servers).** Block `int(y)` holds `f_0(y), …, f_{w−1}(y)`, bit `c` being `f_c(y)`, for all
`y ∈ {0,1}^m`: `S_j = w·2^m`.

**Query.** The client computes `v = 1_S`, draws `z ∈ {0,1}^m` (`m` coins), and sends `q_1 = z` and `q_2 = z ⊕ v`. It
keeps `v` and `c` as state.

**Answer.** Server `j`, for every `E ⊆ [m]` with `|E| ≤ r`, in the public order (by size, then lexicographic), reads
block `int(q_j ⊕ 1_E)`. It sends the `V(m, r)` blocks in that order.

**Reconstruction.** For every listed `E`, let `π_E = [E ⊆ S]` and `t_E = A_{1,E} ⊕ A_{2,E}` (bitwise over the `w`
positions). The client outputs bit `c` of `acc = ⊕_E π_E·t_E`.

## 2. Correctness

**Lemma 1.** For every copy `c`, every `D`-subset `S` and every `z`: `⊕_{U ⊆ S} f_c(z ⊕ 1_U) = a^c_S`.

*Proof.* By linearity, take one monomial `g(y) = Π_{p ∈ T} y_p`, `|T| = D`. If `p ∈ S \ T`, pair `U` with
`U △ {p}`: `g` ignores coordinate `p`, so the paired terms are equal and cancel. Otherwise `S ⊆ T`, so `S = T`
(equal sizes), and the sum is `Π_{p ∈ S} ((z_p ⊕ 0) ⊕ (z_p ⊕ 1)) = 1`. ∎

Split `U ⊆ S` by size:
- if `|U| ≤ r`, then `f_c(z ⊕ 1_U)` is server 1's block for `E = U`;
- if `|U| ≥ r + 1`, then `E = S \ U` has `|E| = D − |U| ≤ r` (as `D = 2r + 1`), and
  `z ⊕ 1_U = (z ⊕ 1_S) ⊕ 1_E = q_2 ⊕ 1_E`, so it is server 2's block for that `E`.

The map `U ↦ U` (small `U`) and `U ↦ S \ U` (large `U`) is a bijection from the subsets of `S` onto
`{E ⊆ S : |E| ≤ r}`, used once with each server. Hence, position by position,
`⊕_{E ⊆ S, |E| ≤ r} (A_{1,E} ⊕ A_{2,E}) = (a^c_S)_{c ∈ [w]}`, that is, `acc[c] = a^c_S` for every `c`, and
`acc[c] = x_{w·s + c} = x_i`. This holds for every database, index and coin vector: perfect correctness.

## 3. Privacy

`q_1 = z` is uniform on `{0,1}^m`. So is `q_2 = z ⊕ v` for each fixed `v`. Each server sees one uniform `m`-bit
string, whatever the index: perfect privacy (`ε_p = 0`). The servers use no coins.

## 4. Circuits and exact counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free. Apart from the
`m` NOT gates of the answer (§4.4), which feed read addresses directly, no circuit has a standalone NOT, a constant
input or two equal inputs. Distinct gates have distinct (truth table, input pair), so none merge.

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

Mechanically, `costs.py` (`test_rdec`) checks `RDEC(M)` on its own: count `= F(M)` for every `M < 3000` and for
every decoder size used at the listed points (`C(m, D) − 1` in the query, `255` in `RSEL(w)`); function on every
valid input for `M ≤ 1100` (every branch of the construction, including the top row with `R = 0`); and an
exhaustive replacement scan over all valid inputs, observing all `M + 1` outputs, for `M ≤ 130`.
### 4.2 Query: `G_Q = F(C − 1) + D·C`

Inputs: the `bitlen(C − 1)` rank wires (the copy wires are not used) and the `m` coins `z`.

1. **Decoder.** `RDEC(C − 1)` on the rank wires gives `u_s = [rank = s]` for `s ∈ [C]`: `F(C − 1)` gates (§4.1).
   Every rank is valid, so the decoder is used on its full valid range.
2. **Membership chains.** For each coordinate `p`, let `R_p` be the set of ranks whose subset contains `p`
   (`|R_p| = C(m − 1, D − 1) ≥ 10`). `v_p = ⊕_{s ∈ R_p} u_s` is computed as a left-to-right XOR chain in the
   *chain order* of `p`:
   - first the *starting pair*: the two smallest ranks whose subset has minimum `p` (when `p ≤ m − D − 1`), or else
     the two smallest ranks whose subset has maximum `p` (when `p ≥ m − D`; these exist because `p ≥ m − D ≥ D`);
   - then the other ranks of `R_p` in increasing order.

   That is `|R_p| − 1` XORs for each `p`, so `m·(C(m − 1, D − 1) − 1)` gates in all.
3. **Masked query.** `q_{2,p} = z_p ⊕ v_p`: `m` XORs. `q_1 = z` is wiring.

Total `F(C − 1) + m·C(m − 1, D − 1) = F(C − 1) + D·C`, using `m·C(m − 1, D − 1) = D·C`.

*No merged gates.* Decoder gates are ANDs and chain gates are XORs, so they cannot merge. Two chains have distinct
starting pairs:
- a minimum-`p` pair contains only subsets with minimum `p`;
- a maximum-`p` pair contains only subsets with maximum `p`;
- a minimum-`p` pair is never a maximum-`p'` pair, because its two subsets have different maxima (the second
  subset of a minimum-pair replaces the largest element of the first).

So the first gates of different chains have different input pairs, and every later chain gate has a distinct
earlier chain gate as an input. The count is exact.

*Function.* On every valid rank exactly one `u_s` is 1, so a chain prefix over a rank set `P` equals `[rank ∈ P]`,
and `v_p = [p ∈ S]`.

*No removable gate.*
- **Decoder gates.** Lemma 2 (§4.1) gives an input at which some decoder outputs change. But several `u_s` may
  change at once, and their contributions could cancel in every `v_p`. So this case is checked mechanically
  **at every listed point**, in one of two ways.

  - **Full form** (listed points with `D ≤ 5` or `C ≤ 12,000`). `costs.py` (`test_query_decoder_scan`) evaluates
    the decoder bit-sliced over all `C` ranks. For every decoder gate and each of its six replacements, it
    re-evaluates the gate's cone inside the decoder, which gives the changed output columns `Δu_s`. Since the
    chains are XOR-linear, `Δv_p = ⊕_{s ∈ R_p} Δu_s`, and the scan asserts that some `Δv_p` is non-zero. The change
    then reaches `q_{2,p} = z_p ⊕ v_p` unchanged. At `(23, 5)` that is 204,732 (gate, replacement) pairs, all
    necessary.
  - **Structural form, check (S1)** (every listed point, `test_query_struct`). Write `M = C − 1`. The top level
    of `RDEC(M)` splits a rank as `t = hi·2^κ + lo`, with `κ = ⌊bitlen(M)/2⌋`, `H_t = ⌊M/2^κ⌋` and
    `R = M mod 2^κ`. It uses a low decoder `RDEC(2^κ − 1)` on the low bits (outputs `B_l`) and a high decoder
    `RDEC(H_t)` on the high bits (outputs `A_H`). Each top-level output is `u_t = A_{hi} ∧ B_{lo}`, except
    `u_M = A_{H_t}` when `R = 0` (§4.1). The two sub-decoders have disjoint inputs, so their gates are separate and
    feed only their own sub-decoder and the top level.
    - *A top-level AND gate.* Its replacement changes only its own output, at some valid rank (Lemma 2). So
      exactly one `u_t` changes there, and `Δv_p = 1` for `p ∈ T_t`.
    - *A low-decoder gate.* `costs.py` builds `RDEC(2^κ − 1)` alone and runs the exhaustive replacement scan over
      all its `2^κ` inputs. This gives, for every replacement, the set of changed outputs `B_l` at each low input
      `l'`. At a valid rank `(H', l')` the changed top-level outputs are exactly `u_{(H', l)}` for those `l`
      (when valid), and none in the top row when `R = 0`.
    - *A high-decoder gate.* The same applies to `RDEC(H_t)` over its `H_t + 1` inputs: at `(H', l')` the
      changed outputs are `u_{(H, l')}` for the changed `A_H` (when valid), and `u_M` itself if `A_{H_t}` changes
      and `R = 0`.

    For every replacement, the test searches the valid ranks for one at which the XOR of the changed outputs'
    subset masks is non-zero, which means some `Δv_p` is odd. It asserts that one exists. This is an exhaustive
    replacement scan of the decoder over all valid ranks, organised by the two-level structure, and it costs
    `O(D·C)` rather than `O(F(C)·C)`.
- **Chain gate `g = g' ⊕ u_{s_j}`** (prefix set `P = P' ∪ {s_j}`, `|P| ≥ 2`). It feeds only later gates of its
  own chain and then `q_{2,p}`, which pass any change on unchanged (the coins are free). It is 1 on `P` and 0 on the
  ranks outside `P` (they exist: `|P| ≤ |R_p| < C`). Replacement by `0`, `1`, `g'`, `¬g'`, `u_{s_j}`, `¬u_{s_j}`
  is separated by, respectively:
  - `s ∈ P` (vs `0`);
  - `s ∉ P` (vs `1`);
  - `s = s_j` (vs `g'`);
  - `s ∉ P` (vs `¬g'`);
  - `s ∈ P'` (vs `u_{s_j}`);
  - `s ∉ P` (vs `¬u_{s_j}`).

  For the first gate of a chain, `g' = u_{s_1}` is a decoder output, and the same separations apply.
- **`q_{2,p} = z_p ⊕ v_p`:** the coins and `v_p` take the input pairs `(0,0)`, `(0,1)`, `(1,0)` over the valid
  executions, which separate an XOR from its six replacements, and `q_{2,p}` is an output.
- **Equality with other wires.** A chain gate equals another wire, or the negation of one, as a function of the
  rank, only if its rank set coincides with that wire's set or the complement. Coincidences with decoder wires
  occur for some `(m, D)`: for example, a chain prefix that is an aligned block of consecutive ranks. **For every
  listed `(m, D)`** this is excluded mechanically.
  - **Structural checks (S2), (S3)** (every listed point, `test_query_struct`). By Lemma 2b (§4.1), every wire of
    `RDEC(M)` and every rank literal has, as its set of ranks, one of three kinds:
    - a *low-field* set `{t : lo(t) ∈ X}`, a union of full columns `{t valid : lo(t) = l}` (low-decoder wires and
      low literals);
    - a *high-field* set `{t : hi(t) ∈ Y}`, a union of full rows `{t valid : hi(t) = H}` (high-decoder wires and
      high literals);
    - a singleton (top-level gates).

    The complements of the first two kinds are again of those kinds. Every chain gate has a prefix set `P` with
    `2 ≤ |P| ≤ |R_p| ≤ C − 2`, since `C − |R_p| = C(m − 1, D) ≥ 2`. So `P` is neither a singleton nor the
    complement of one.
    - **(S2)** asserts that no chain prefix is a union of full rows or a union of full columns. Row and column
      counts are kept incrementally along each chain. Hence no chain gate equals a decoder wire, a rank literal,
      or the negation of either.
    - **(S3)** asserts that the prefix sets of all chains are pairwise distinct. It uses 63-bit Zobrist digests
      (the XOR of a fixed random word per rank), sorted. Equal sets always give equal digests, so a collision
      could only make the check fail.

    Within one chain, prefixes strictly grow. A chain gate is never the negation of another chain gate: that would
    need `R_p ∪ R_{p'}` to be all ranks, but `C(m − 2, D) ≥ 1` subsets avoid both `p` and `p'`. Chain gates are
    non-constant because `2 ≤ |P| ≤ C − 2`. Decoder wires among themselves are covered by Lemma 2b. The
    coin-dependent gates `q_{2,p}` are separated by `z`.
  - **Full form** (listed points with `D ≤ 5` or `C ≤ 12,000`, `test_query_wires`). Independently, the whole rank
    part of the query circuit is evaluated on every rank, in chunks of 2,048 ranks. The test checks that
    `v_p = [p ∈ S]`, that every gate is non-constant, and that the rank functions of all wires (input literals,
    decoder gates and chain gates) are pairwise distinct and never the negation of one another. Each wire keeps a
    running BLAKE2b digest of its column and of the column's complement; a digest collision could only make the
    check fail.

  The pairs `(6, 3)`, `(9, 3)` and `(10, 3)` fail both forms (a chain prefix equals a decoder wire), so they are
  **not listed**, although the cost theorem holds for them. All 30 listed points pass (S1)–(S3). The points
  checked in full form pass that too.

`costs.py` (`test_query_listed`) checks `G_Q` by building and counting the whole circuit at every listed point in full
form. At the other listed points it builds and counts the decoder `RDEC(C − 1)` (`= F(C − 1)`), and the `D·C`
chain and masking gates follow from the construction (one chain of `|R_p| − 1` XORs per coordinate, all distinct by
the starting pairs and (S3)). `test_query`, at `(6, 3)`, `(7, 3)`, `(8, 3)`, `(10, 5)` and `(14, 7)` (with `w = 2`), checks
the count and that `q_1 = z`, `q_2 = z ⊕ 1_S` and the state equals `1_S` on every index and coin vector (sampled
for `(10, 5)`; every index with random coins for `(14, 7)`). For `m ≤ 8` it runs the exhaustive single-gate
replacement scan over all valid `(index, coins)`.

At `(7, 3)`: `F(34) + 3·35 = 52 + 105 = 157`.

### 4.3 Preprocessing: `G_P,j = w·Z(m, D)`

Each copy (bit position `c` of every block) is built separately, by the subset zeta transform.
- Start from `F(y) = a^c_T` when `y = 1_T`, `|T| = D` (an input wire), and `F(y) = 0` otherwise (a constant).
- For `p = 0, …, m − 1` and every `y` with `y_p = 1`, set `F(y) ← F(y) ⊕ F(y ⊕ e_p)`.

A step charges a gate exactly when both operands are non-constant; otherwise the result is a wire (or the constant
stays). At the end `F(y) = f_c(y)`, which is written to bit `c` of block `int(y)` (a constant 0 when `|y| < D`).

*Invariant and count.* Before step `p`, `F(y)` is the XOR of `a^c_T` over the `D`-sets `T` with
`T ∩ [p, m) = supp(y) ∩ [p, m)` and `T ∩ [0, p) ⊆ supp(y)`. Write `t = |supp(y) ∩ [p, m)|` and
`a = |supp(y) ∩ [0, p)|`. Then `F(y)` is non-constant iff `t ≤ D ≤ t + a`.

Step `p` combines `y` (with `y_p = 1`, upper weight `t ≥ 1`) and `y ⊕ e_p` (upper weight `t − 1`). Both are
non-constant iff `t ≤ D` and `a ≥ D − t + 1`. Counting the upper part (`p` together with `t − 1` of the
`m − p − 1` coordinates above `p`) and the lower parts of weight at least `D − t + 1` gives exactly `Z(m, D)` gates
per copy. The `w` copies are disjoint, so `G_P,j = w·Z(m, D)`. Example: `Z(7, 3) = 192`, `Z(11, 5) = 5,120`.

*Distinct forms.* The gate of step `p` at `y` (with `y_p = 1`) outputs the XOR of `a^c_T` over the family
`𝒯 = {T : |T| = D, T ∩ (p, m) = Up, T ∩ [0, p] ⊆ supp(y)}`, where `Up = supp(y) ∩ (p, m)`. Let
`a' = |supp(y) ∩ [0, p]| = a + 1`. The gate condition `a ≥ D − t + 1` reads `a' > D − |Up| ≥ 1`. So each member
picks `D − |Up| ≥ 1` of the `a' > D − |Up|` lower elements. Then:
- every lower element lies in some member, but in not all of them;
- `𝒯` has at least two members;
- the union of `𝒯` is `supp(y)`;
- the intersection of `𝒯` is exactly `Up`;
- `p` is the largest element of `supp(y) \ Up`.

So the form determines `(y, p)`, and distinct gates have distinct forms with at least two terms. A gate is therefore never a constant, an input `a^c_T`, or another wire. It is never the
negation of a wire either, since forms are homogeneous linear. Replacing a gate by any of its six alternatives
changes the form of some stored bit, so no preprocessing gate is removable.

*Every stored bit is used.* Block `int(y)` is read by the `E = ∅` read whenever `q_j = y`, which happens on some
execution for every `y`, and every bit of a read block is an answer output (§4.4). So no stored bit is padding
(kind 1). This includes the blocks with `|y| < D`, which hold zeros but are still read and forwarded.

`costs.py` (`test_preprocess`) builds the per-copy circuit for every admissible `(m, D)` with `m ≤ 16` and checks
the count against `Z(m, D)`. For `m ≤ 11` it computes the exact XOR-linear form of every wire and checks three
things:
- every stored bit's form is `f(y)`;
- all wire forms are distinct;
- every gate has at least two terms.

`test_listed` recomputes `Z` by brute force over `(p, y)` for every listed point with `m ≤ 14`.

### 4.4 Answer: `G_A,j = m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`

The read for `E` has base 0 and offset `q_j ⊕ 1_E`: bit `p` of the offset is `q_{j,p}` for `p ∉ E` and `¬q_{j,p}`
for `p ∈ E`. The circuit computes `¬q_{j,p}` once per coordinate and reuses it: `m` NOT gates, each used since
`r ≥ 1`. Each NOT feeds read addresses directly, so its negation cannot be absorbed into a consuming two-input gate
(rules §5, kind 3 exemption). There are `V(m, r)` read nodes. Their addresses `int(q_j ⊕ 1_E)` lie in
`[0, 2^m) = [0, S_j/w)` and are pairwise distinct for every `q_j`, so `B_j = V(m, r)` and no read is a static
duplicate (kind 4). Every bit of every read block is an answer output, so `U_j = w·V(m, r)`. The answer is the
concatenation of the reads (wiring), `C_a,j = w·V(m, r)`.

`costs.py` (`test_answer`, with `w ∈ {2, 4}`) builds the answer circuit at `(6, 3)`, `(7, 3)`, `(8, 3)`, `(10, 5)` and
`(14, 7)`. It checks `m` gates and `V(m, r)` reads. On a random database and every `q` (64 random `q` for `m ≥ 10`), it checks
that the addresses are exactly `{q ⊕ 1_E}`, pairwise distinct, and that the outputs equal the blocks `f(q ⊕ 1_E)`.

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

`costs.py` (`test_rsel`) checks the count for every `d ≤ 1100`, the function on every `v` for `y = 0` and every unit
vector `y` for `d ≤ 300`, and an exhaustive replacement scan over every `y ∈ {0,1}^d` and every valid `v` for
`d ≤ 12` (covering `G = 1`, odd list lengths in the mux tree, and `e = 1`: `d = 5, 9`).
### 4.6 Reconstruction: `G_R = Σ_{s=2..r} C(m, s) + w·(3V(m, r) − 2) + RSEL(w)`

Inputs: the answers `A_1`, `A_2` (`V = V(m, r)` blocks of `w` wires each, in the public order), the client state
`v = 1_S` (`m` wires) and the copy number `c` (15 wires).

- **Predicates.** `π_∅ = 1` (no wire). `π_{p} = v_p` is a wire. For `|E| ≥ 2`, `π_E = π_{E \ {max E}} ∧ v_{max E}` is
  one AND. That is `Σ_{s=2..r} C(m, s)` gates, and `π_E = [E ⊆ S]`.
- **Combine.** For every `E` and position `p ∈ [w]`, `t_E[p] = A_{1,E}[p] ⊕ A_{2,E}[p]`: `w·V` XORs.
- **Accumulate.** `acc[p] = t_∅[p]`, then for each `E ≠ ∅` in order `acc[p] ← acc[p] ⊕ (π_E ∧ t_E[p])`:
  `2w·(V − 1)` gates.
- **Select.** Output `RSEL(w)(acc, c)` (§4.5, `d = w`, index on `bitlen(w − 1) = 15` wires):
  `RSEL(32768) = 2·32768 + 2·128 − 3 + F(255) = 66,093` (`λ = 8`, `G = 128`, `F(255) = 304`, `32768 mod 256 = 0`).

Total `Σ_{s=2..r} C(m, s) + w(3V − 2) + RSEL(w)`. Function: `acc[p] = ⊕_{E ⊆ S} t_E[p] = a^p_S` for every `p` (§2), so
the output is `a^c_S = x_i`.

*No removable gate, over real executions only.* The separating executions are protocol executions `(x, i, z)`. Most
of them use a database with a single non-zero coefficient `a^c_T = 1` in the selected copy `c`, so that
`f_c(y) = [T ⊆ supp(y)]`. Write `A_1 = A_{1,E}[c] = [T ⊆ z ⊕ 1_E]` and `A_2 = A_{2,E}[c] = [T ⊆ z ⊕ 1_S ⊕ 1_E]`.
Since `|E| ≤ r < D`, these executions give:
- **(e1)** `T = S`, `z = 1_S ⊕ 1_E`: `A_{1,E} = 1`, `A_{2,E} = 0`. For `E' ≠ E`: `t_{E'} = [(E △ E') ∩ S = ∅]`, which is 0
  for every `E' ⊆ S` with `E' ≠ E`.
- **(e2)** `T = S`, `z = 1_E`: `A_{1,E} = 0`, `A_{2,E} = 1`.
- **(e3)** the zero database: everything 0.
- **(e4)** `T = S`, `z = 1_S`: `t_{E'} = [E' ∩ S = ∅]`, so `t_∅ = 1`.

For any `E` (with `|E| ≤ r`) the index set `S` can be chosen with `E ⊆ S` or with `E ⊄ S`. The selection is
linear: by §2, `acc[c] = a^c_S` on every execution. So replacing a gate changes the output exactly when it changes
that gate's contribution to `acc[c]`.
- *`t_E[c] = A_1 ⊕ A_2`* (take `E ⊆ S`, so `π_E = 1` and the change reaches `acc[c]`):
  - vs `0`: (e1);
  - vs `1`: (e3);
  - vs `A_1`: (e2);
  - vs `¬A_1`: (e3);
  - vs `A_2`: (e1);
  - vs `¬A_2`: (e3).
- *`π_E ∧ t_E[c]`* (it is a term of the accumulation chain, so a change reaches `acc[c]`):
  - vs `0` and vs `¬π_E`: `E ⊆ S`, (e1);
  - vs `1`: (e3);
  - vs `π_E`: `E ⊆ S`, (e3);
  - vs `t_E`: `E ⊄ S` with (e1)'s database and `z = 1_S ⊕ 1_E`, giving `t_E = 1`, `π_E = 0`;
  - vs `¬t_E`: (e3).
- *Accumulation XOR `acc_j = acc_{j−1} ⊕ m_E`* (`m_E = π_E ∧ t_E[c]`). On (e4), every `t_{E'}` with `E' ≠ ∅` and
  `π_{E'} = 1` has `E' ⊆ S`, so `t_{E'} = [E' ∩ S = ∅] = 0`. Hence every masked term is 0 and every partial
  accumulator is 1. Replacements:
  - vs `0`, `m_E`, `¬acc_{j−1}`: (e4);
  - vs `1`, `¬m_E`: (e3);
  - vs `acc_{j−1}`: (e1) with `E ⊆ S`, where `m_E = 1` and all other masked terms are 0.
- *Predicate AND `π_E`* (`|E| ≥ 2`). Forcing `π_E` from 1 to 0 (`E ⊆ S`, execution (e1)) changes `m_E` from 1 to 0.
  It changes no other term: every superset `E'' ⊆ S` has `t_{E''} = 0`. Forcing `π_E` from 0 to 1 (`E ⊄ S`,
  database `T = S`, `z = 1_S ⊕ 1_E`) changes `m_E` from 0 to `t_E = 1`. A superset `E''` built on `E` then has
  predicate equal to the AND of `v` over `E'' \ E`, which is 1 only if `E'' \ E ⊆ S`. But then
  `t_{E''} = [(E'' \ E) ∩ S = ∅] = 0`. So exactly one term changes. The six replacements of
  `π_E = π_{E'} ∧ v_q` produce one of these two forcings on executions with the appropriate `(π_{E'}, v_q)`:
  - `(1, 1)` and `(1, 0)` and `(0, 1)` for `E' ⊆ S` or `q ∈ S` as needed;
  - all are realisable by choosing `S`.
- *Selector gates.* On real executions `acc = (a^p_S)_{p ∈ [w]}` is an arbitrary vector of `{0,1}^w` (the database
  is arbitrary), and `c` is arbitrary. So the selector sees its whole domain, and the full-domain argument of §4.5
  applies verbatim.
- *Other existing wires.* On the executions above, each gate's value pattern differs from that of every other
  wire and its negation: the gates of different positions `p` depend on different copies, and within a position
  the `t_E`, masked terms and partial accumulators are separated by (e1) to (e4) for different `E`. The scan below
  confirms it on the small cases.

`costs.py` (`test_reconstruct`) builds the circuit at `(m, D, w) = (6, 3, 2)`, `(7, 3, 4)`, `(8, 3, 2)`, `(10, 5, 2)` and
`(14, 7, 2)`.
It checks the count against the formula. It then evaluates the circuit on 3,000 real executions per case:
executions (e1) to (e4) and the disjoint-`T` execution for the first index sets and every copy and read set, plus
random executions. On these it checks that the output is `x_i`, and the exhaustive single-gate replacement scan
finds no removable gate. A scan over valid executions that finds every gate necessary is conclusive. At `(14, 7, 2)`
the test checks the count and the function on 400 random executions (4 databases). The argument above does not
depend on `D`, and the scans at `D = 3, 5` exercise every gate type. `test_protocol` runs the whole protocol (query
with coins, answers with read nodes, reconstruction) on random databases at `(7, 3, 2)`, `(8, 3, 4)` and `(10, 5, 2)`
for every index, and at `(14, 7, 2)` for 60 random indices.

### 4.7 Cost script and small-case tests (rules §8.5)

`costs.py` builds every circuit with the procedures `rdec`, `build_query`, `build_preprocess`, `build_answer`,
`build_rsel` and `build_reconstruct`. The pseudocode is §4.1–4.6, and the same code path runs at every parameter;
the block width is a parameter, and the tests use `w ∈ {2, 4}`. The gate builder absorbs negations into truth tables
except for the answer's NOT gates, merges identical gates, and counts the gates and read nodes reachable from the
outputs.

- `{"mode": "client_test", "k": 9}` (about 17 s, 200 MB peak) runs:
  - `test_rdec` (§4.1) and `test_rsel` (§4.5);
  - `test_query` (§4.2, small cases);
  - `test_reconstruct` (§4.6).
- `{"mode": "query_listed_test", "k": 9}` (about 37 s, 310 MB peak) runs `test_query_listed` (§4.2). At the listed
  points in full form (`D ≤ 5` or `C ≤ 12,000`, 21 points) it builds and counts the query circuit, and runs
  `test_query_wires` and `test_query_decoder_scan`. At the other 9 points it builds and counts `RDEC(C − 1)`.
- `{"mode": "server_test", "k": 9}` (about 27 s, 300 MB peak) runs:
  - `test_preprocess` (§4.3), `test_answer` (§4.4) and `test_protocol` (§4.6);
  - the split-download tests of part B: `sd_test_answer`, `sd_test_reconstruct`, `sd_test_protocol` and
    `sd_test_listed`;
  - `test_listed`: at the 30 listed points it recomputes `n0`, `S_j`, `R_j = B_j = |E list|`, `U_j`, `G_A`, `C_q`,
    `C_a` and `G_P`, with `Z` by brute force for `m ≤ 14`, and `G_R` term by term.
  - `test_query_struct_listed`: the structural query checks (S1)–(S3) of §4.2 at all 30 listed points, after
    checking that `colex_masks` and `chain_orders_masks` agree with `subsets_colex` and `chain_order` on small
    cases. Mode `query_struct_test` runs it alone.

  The mode also prints all 62 listed points and the nominations at `10^k`.
- `small_case_test()` (also mode `small_case_test`) runs all three. It is the callable required by rules §9.
- `{"mode": "size", "k": K}` prints the listed points and the nominations at `10^K`.

## 5. The cost theorem

Collecting §4, each server has:
- `S_j = w·2^m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`;
- `G_A,j = m`, `G_P,j = w·Z(m, D)`;
- `C_q,j = m`, `C_a,j = w·V(m, r)`.

The client has `G_Q = F(C − 1) + D·C` and `G_R = Σ_{s=2..r} C(m, s) + w(3V(m, r) − 2) + RSEL(w)`. Both servers are
identical, so

    W = w·V(m, r) + m,   S = w·2^m,   C = m + w·V(m, r),   L = G_Q + G_R,   P = w·2^m + w·Z(m, D),

with perfect correctness and privacy, exact (not bounds) for every `(m, D)` in the range. `costs.py` evaluates
exactly these expressions (`fd_costs`, `point`, `Z`, `F`, `RSEL`).

**No padding (rules §5), at every listed point.**
1. Every stored bit is used (§4.3).
2. Every query bit feeds a read address. Every answer bit (block `E`, position `p`) is used by the client when
   `c = p` and `E ⊆ S`. No two message bits are equal on every execution: query bits are uniform and independent,
   and answer bits are evaluations at distinct points, separated by single-monomial databases.
3. No removable gate or read (§4.2–4.6). For the query this includes the exhaustive wire-distinctness check at each
   listed point.
4. No static duplicate read (the addresses `q ⊕ 1_E` are pairwise distinct).
5. No error or leakage.

## 6. Native points and nominations of part A

The 30 listed finite-difference points (`n0 = w·C(m, D)`; both servers identical):

| `(m, D)` | `C(m, D)` | `n0` | `S/n0` | `R = V(m, r)` | `W` | `L` | `P` |
|---|---:|---:|---:|---:|---:|---:|---:|
| (7, 3) | 35 | 1,146,880 | 3.66 | 8 | 262,151 | 787,146 | 10,485,760 |
| (8, 3) | 56 | 1,835,008 | 4.57 | 9 | 294,920 | 885,539 | 24,412,160 |
| (11, 3) | 165 | 5,406,720 | 12.41 | 12 | 393,227 | 1,180,905 | 245,628,928 |
| (12, 3) | 220 | 7,208,960 | 18.62 | 13 | 425,996 | 1,279,435 | 507,478,016 |
| (13, 3) | 286 | 9,371,648 | 28.64 | 14 | 458,765 | 1,378,008 | 1,036,582,912 |
| (14, 3) | 364 | 11,927,552 | 45.01 | 15 | 491,534 | 1,476,631 | 2,101,280,768 |
| (10, 5) | 252 | 8,257,536 | 4.06 | 56 | 1,835,018 | 5,507,186 | 96,796,672 |
| (11, 5) | 462 | 15,138,816 | 4.43 | 67 | 2,195,467 | 6,589,820 | 234,881,024 |
| (12, 5) | 792 | 25,952,256 | 5.17 | 79 | 2,588,684 | 7,771,477 | 545,456,128 |
| (13, 5) | 1,287 | 42,172,416 | 6.37 | 92 | 3,014,669 | 9,052,432 | 1,220,673,536 |
| (14, 5) | 2,002 | 65,601,536 | 8.18 | 106 | 3,473,422 | 10,433,019 | 2,652,209,152 |
| (15, 5) | 3,003 | 98,402,304 | 10.91 | 121 | 3,964,943 | 11,913,618 | 5,632,425,984 |
| (16, 5) | 4,368 | 143,130,624 | 15.00 | 137 | 4,489,232 | 13,494,715 | 11,756,863,488 |
| (17, 5) | 6,188 | 202,768,384 | 21.18 | 154 | 5,046,289 | 15,176,853 | 24,229,380,096 |
| (18, 5) | 8,568 | 280,756,224 | 30.60 | 172 | 5,636,114 | 16,960,662 | 49,472,602,112 |
| (19, 5) | 11,628 | 381,026,304 | 45.09 | 191 | 6,258,707 | 18,846,844 | 100,348,985,344 |
| (20, 5) | 15,504 | 508,035,072 | 67.63 | 211 | 6,914,068 | 20,836,237 | 202,603,102,208 |
| (23, 5) | 33,649 | 1,102,610,432 | 249.30 | 277 | 9,076,759 | 27,433,385 | 1,641,968,041,984 |
| (14, 7) | 3,432 | 112,459,776 | 4.77 | 470 | 15,400,974 | 46,231,512 | 2,022,309,888 |
| (15, 7) | 6,435 | 210,862,080 | 5.09 | 576 | 18,874,383 | 56,675,922 | 4,831,838,208 |
| (16, 7) | 11,440 | 374,865,920 | 5.73 | 697 | 22,839,312 | 68,610,928 | 11,139,710,976 |
| (17, 7) | 19,448 | 637,272,064 | 6.74 | 834 | 27,328,529 | 82,142,848 | 24,903,483,392 |
| (18, 7) | 31,824 | 1,042,808,832 | 8.24 | 988 | 32,374,802 | 97,380,931 | 54,267,871,232 |
| (19, 7) | 50,388 | 1,651,113,984 | 10.41 | 1,160 | 38,010,899 | 114,437,986 | 115,835,404,288 |
| (20, 7) | 77,520 | 2,540,175,360 | 13.53 | 1,351 | 44,269,588 | 133,431,410 | 243,228,606,464 |
| (21, 7) | 116,280 | 3,810,263,040 | 18.04 | 1,562 | 51,183,637 | 154,484,012 | 504,238,440,448 |
| (22, 7) | 170,544 | 5,588,385,792 | 24.59 | 1,794 | 58,785,814 | 177,725,029 | 1,035,148,722,176 |
| (23, 7) | 245,157 | 8,033,304,576 | 34.22 | 2,048 | 67,108,887 | 203,291,562 | 2,109,416,144,896 |
| (24, 7) | 346,104 | 11,341,135,872 | 48.47 | 2,325 | 76,185,624 | 231,329,830 | 4,275,065,421,824 |
| (25, 7) | 480,700 | 15,751,577,600 | 69.80 | 2,626 | 86,048,793 | 261,996,678 | 8,629,518,794,752 |

`S = w·2^m` and `C = W` for every point. `(23, 5)` and `(m, 7)` for `m ≥ 18` pad to `n = 10^9` (rules §5.1), and
every other point is below `10^9`. All serve the larger grid sizes by copies (rules §5.2).

**Nominated direct sums (rules §5.3).** `nominations(k)` searches, for each budget `σ ∈ {4, 16, 64}` (storage
`S ≤ σn`) and for the storage cap `S ≤ max(1000n, 10^14)`, over ordered pairs
`(X, Y)` of distinct listed points, with `b(a) = max(1, ⌈(n − a·n_X)/n_Y⌉)`:
- if `X` has the lower `W` per data bit, `a` is the largest value in `[1, ⌈n/n_X⌉]` with `S ≤ σn` found by binary
  search; otherwise `a = 1`;
- then it takes the best feasible `a` within 3 of that value.

It keeps the feasible sum with the least `(W, S, ids)`, and nominates it when its `W` is below that of every single
point's copies within the same budget. That gives at most 4 nominations per grid size. Examples:

| `k` | `σ` | `(X, a, Y, b)` | `W/n` | `S/n` |
|---:|---:|---|---:|---:|
| 9 | 4 | ((11,5), 28, (7,3), 503) | 0.1933 | 3.989 |
| 9 | 64 | ((18,5), 1, (19,5), 2) | 0.0182 | 42.95 |
| 10 | 4 | ((11,5), 291, (7,3), 4,879) | 0.1918 | 3.999 |
| 11 | 16 | ((21,7), 13, (20,7), 20) | 0.0155 | 15.81 |
| 11 | 64 | ((23,7), 3, (25,7), 5) | 0.0063 | 63.22 |
| 11 | cap | ((25,7), 6, (23,5), 5) | 0.0056 | 79.72 |
| 12 | 4 | ((11,5), 29,193, (7,3), 486,584) | 0.1917 | 4.000 |
| 12 | 16 | ((21,7), 142, (20,7), 181) | 0.0153 | 15.98 |
| 12 | 64 | ((25,7), 45, (24,7), 26) | 0.0059 | 63.77 |
| 12 | cap | ((25,7), 63, (23,5), 7) | 0.0055 | 71.19 |
| 24 | 4 | ((11,5), 29,194,111,726,721,938, (7,3), 486,568,528,778,698,990) | 0.1916 | 4.000 |

Mode `size` prints all of them (with exact `S` and `W`) at any `k`. Their costs are the rules' §5.3 conversions of
the native values above. Perfect privacy on both parts makes every sum valid. Part C adds the
nominated finite-difference ⊕ split-download sums (`σ = 1.1, 2`).

At `k = 10` the copies of a single point beat every sum within `σ = 16`, `64` and the cap, so none is nominated
there: `(20, 7)` × 4 gives `W = 0.0177n`, and `(24, 7)` padded gives `W = 0.0076n`. With the degree-7 points, the
best server work within `σ = 16` is about `0.0153n` for `k ≥ 11` (it was `0.0313n` with degree ≤ 5). Within
`σ = 64` it is about `0.0059n` (was `0.0164n`), and within the cap about `0.0055n` (was `0.0082n`).

## 7. Relation to published work, and what is new (all parts)

- **The scheme.** It is the two-server finite-difference PIR with an odd-degree multilinear polynomial per copy and
  one 4 KiB record per evaluation point. The challenge's starter theorem states it for large `m` and attributes it to
  Henzinger–Ragavan. It belongs to the polynomial-interpolation family of information-theoretic PIR (Beimel, Ishai,
  Kushilevitz and Raymond; Woodruff and Yekhanin).
- **What is new here.**
  1. **Small dimensions plus copies and direct sums** (first listed in my submission `116e7f01`). The storage ratio `S/n0 = 2^m/C(m, D)` is smallest near
     `m = 2D`: `3.66` at `(7, 3)` and `4.43` at `(11, 5)`. Listing these and letting the board form copies and the
     nominated sums puts the scheme inside the `σ = 4` budget with `W ≈ 0.19n`. Within `S ≤ 4n` the best of my
     earlier XOR-table points has `W ≈ 0.49n` (chained tables, `6c2d3d9d`). At `σ = 64` and `n = 10^9`, the sum
     `((18,5), 1, (19,5), 2)` has `W = 1.82·10^7`. The starter's best listed option within `64n` there is
     `(16, 5)` × 7 copies, `W = 3.14·10^7`.
  2. **A cheaper reconstruction.** The client XORs the two servers' blocks for the same `E` before masking (one
     mask per `E` instead of one per block), and selects with `RSEL(w)` instead of a multiplexer tree:
     `G_R = Σ C(m, s) + w(3V − 2) + RSEL(w)`, against `Σ C(m, s) + w(4V − 3) + 3(w − 1)` in the starter. At the
     starter's own headline point `(23, 5)` at `n = 10^9`, this gives `L = 27,433,385` against `36,308,680`, 24.4% less,
     with identical `W`, `S`, `C` and `P`. The starter's unranking query is smaller, but the reconstruction
     dominates `L`. At `(16, 5)` the figures are `13,494,715` against `17,957,747`.
  3. **A full no-padding argument for the reconstruction over real executions** (§4.6), and an exhaustive
     wire-distinctness check of the query at every listed point (§4.2). The check revealed that `(6, 3)`, `(9, 3)`
     and `(10, 3)` would contain a redundant query gate under this construction, so they are not listed.
  4. **Degree 7 with structural checks (this submission).** Listing `(m, 7)` up to `m = 25` (`C(25, 7) = 480,700`)
     needs the structural query checks (S1)–(S3) of §4.2, which cost `O(D·C)`. With them, the best server work
     within `S ≤ 16n` roughly halves for `n ≥ 10^11`, and within `S ≤ 64n` it falls about 2.7-fold.
  5. **Compositions with split download (part C).** Split download (part B, from my submission `624c8f03`) meets
     the storage floor `S = ⌈n/2⌉`. Nominated direct sums of the two theorems' points give `W = 0.366n` within
     `S ≤ 2n` and `W = 0.446n` within `S ≤ 1.1n`, against `W ≈ 0.5n` for split download alone.
- **Split download.** Sending the whole database is the folklore baseline of PIR (Chor, Goldreich, Kushilevitz and
  Sudan, *Private Information Retrieval*, FOCS 1995 / J. ACM 1998). Splitting it between two servers that store
  different halves uses the rules' permission for different structures (§2) and their storage floor (§4.3).
# Part B. Split download

Part B is the split-download theorem of my earlier submission `624c8f03`, restated in full here so that this
submission is self-contained, with the same circuits and proofs. It is listed at the split-download sizes that the
compositions of part C use.

### B.0 The theorem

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
with `λ = ⌈bitlen(d − 1)/2⌉`, `G = ⌈d/2^λ⌉`, and `F` the range-decoder count of §4.1 (part A). Hence, since `S_2 ≥ S_1`,

    W = w·⌈h/w⌉,   S = h = ⌈n0/2⌉,   C = h,   L = RSEL(n0),   P = h.

**Executable form.** `costs.py` computes these as `sd_costs(n0)` and `sd_point(n0)` for every Python integer `n0 ≥ 2`
(the input is validated: `type(n0) is int` and `n0 ≥ 2`). It builds the circuits with `sd_build_answer(n0, j)`
and `sd_build_reconstruct(n0)` for any such `n0`.

### B.1 The scheme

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
  `RSEL(n0)(y, i)` (§4.5).

### B.2 Correctness

`a_2 = x[0, h)` and `a_1 = x[h, n0)`, so `y_u = x_u` for every `u ∈ [0, n0)`, on every execution. `RSEL(n0)`
outputs `y_i` for every valid `i ∈ [0, n0 − 1]` (§4.5), which is `x_i`. The scheme uses no coins and has no failure
event, so it is perfectly correct (`ε_c = 0`).

### B.3 Privacy

Server `j` receives `q_j`, the empty string, for every index `i` and every value of the client's coins (there are
none). So the distribution of a server's view is the same point mass for every index, and the statistical
distance between any two indices is exactly 0 (`ε_p = 0`, perfect privacy). The servers do not interact and use
no coins.

### B.4 Answer: `R_j = B_j = ⌈S_j/w⌉`, `U_j = S_j`, `G_A,j = 0`, `C_a,j = S_j`

No circuit of part B has a constant input, two equal inputs or a standalone NOT. Distinct gates have distinct
(truth table, input pair), so none merge.

- *Reads.* Read node `t` addresses block `t ∈ [0, ⌈S_j/w⌉)`, which is the range required by rules §3 on every
  execution. The addresses are constants, pairwise distinct, so `B_j = R_j = ⌈S_j/w⌉` on every execution.
- *Used bits.* Every stored position `p < S_j` is output wire `p mod w` of read `⌊p/w⌋`, and that wire is an
  answer wire, so it feeds an output. Hence every stored bit is used on every execution and `U_j = S_j`. There are
  no alignment gaps: one structure per server, starting at position 0.
- *Gates.* None: the answer wires are read-node outputs. `G_A,j = 0`, so `W_j = w·R_j`.
- *Layout.* Bit `p` of `DS_j` is at position `p`. So the `S_j` stored bits occupy blocks `0, …, ⌈S_j/w⌉ − 1`,
  and the last block holds `S_j − (⌈S_j/w⌉ − 1)w ∈ [1, w]` stored bits.

At `n0 = 621,529,600` (the split-download part of the scored candidate), each server stores `310,764,800` bits
in `9,484` blocks, so `W_j = 32768 · 9,484 = 310,771,712`.

`costs.py` (`sd_test_answer`) builds both answer circuits for 46 small `n0` (2 to 40, 64, 65, 100, 257, 1000, 1025, 4097)
and six `n0` spanning one to four blocks per server, with full and partial last blocks (`w`, `w + 1`, `2w`,
`2w + 1`, `3w + 5`, `4w − 1`). It checks:
- gate count 0 and read count `⌈S_j/w⌉`;
- the read addresses are exactly `0, …, R_j − 1` with empty offsets, all in range;
- on random databases, evaluated with the read nodes, the answer equals the stored half.

### B.5 Reconstruction: `G_R = RSEL(n0)`, `G_Q = 0`

The reconstruction circuit is `RSEL(n0)` applied to `y = (a_2 ‖ a_1)` and the `ℓ = bitlen(n0 − 1)` index wires.
The concatenation is wiring, so `G_R = RSEL(n0)`. `RSEL` needs `d ≥ 2` and an index on `bitlen(d − 1)` wires: here
`d = n0 ≥ 2`, and the index has exactly `bitlen(n0 − 1)` wires, as rules §3 prescribes for the index. There is no
query circuit: `G_Q = 0`.

*No removable gate, over real executions.* The reconstruction's inputs are the answers actually produced (and the
index). Over protocol executions `(x, i)`, `(a_2 ‖ a_1) = x` ranges over **all** of `{0,1}^{n0}` and `i` over all of
`[0, n0 − 1]`. So the real executions of the reconstruction circuit are exactly the full domain
`{0,1}^d × [0, d − 1]` of `RSEL(d)` with `d = n0`. The full-domain argument of §4.5 (every gate separated from its
six replacements by some `(y, v)`) therefore applies verbatim. It uses only executions in this domain, so no gate of
the reconstruction is removable, and no gate equals another existing wire or its negation on every execution.

`costs.py` (`sd_test_reconstruct`) checks the count `= RSEL(n0)` for all 46 small `n0`. For `n0 ≤ 12` it runs the
function check and the exhaustive single-gate replacement scan over **every** protocol execution (every database
`x ∈ {0,1}^{n0}` and every index `i`, with the answers `a_1 = x[h, n0)`, `a_2 = x[0, h)` that the servers send).
For larger `n0` it checks the function on every index for random databases. `sd_test_protocol` runs the whole
protocol: answer circuits with read nodes, then reconstruction. It uses random databases at
`n0 ∈ {5, 33, 1000, 2w + 1, 4w − 1}`, with every index for `n0 ≤ 1000` and 304 indices otherwise (including
`0, h − 1, h, n0 − 1`).

### B.6 Collected costs and no padding

Collecting B.1–B.5:
- server 1: `S_1 = n0 − h`;
- server 2: `S_2 = h`;
- each server: `R_j = B_j = ⌈S_j/w⌉`, `U_j = S_j`, `G_A,j = G_P,j = C_q,j = 0` and `C_a,j = S_j`;
- client: `G_Q = 0` and `G_R = RSEL(n0)`.

These are exact for every integer `n0 ≥ 2`, with perfect correctness and privacy.

**No padding (rules §5).**
1. Every stored bit is used on every execution (B.4).
2. There are no query bits. Every answer bit `a_j[u]` is a distinct database bit. It is the selected bit (the
   output) when `i` is its index, so the client does not ignore it on every execution. No two answer bits are equal
   on every execution (they are distinct database bits).
3. No removable gate (§4.5, B.5). No removable read: read `t` carries stored bits `tw, …` that are output, and no
   other wire carries them.
4. No static duplicate read: the constant addresses are pairwise distinct.
5. No subcircuit that only adds error or leakage: there is no error and no leakage.

`costs.py` (`sd_test_listed`, in mode `server_test`) checks every listed split-download point:
- `S_1 + S_2 = n0`, `max_j S_j = ⌈n0/2⌉` and `(R_j − 1)w < S_j ≤ R_j w`;
- `B_j = R_j`, `U_j = S_j`, `G_A,j = G_P,j = C_q,j = 0` and `C_a,j = S_j`;
- `RSEL(n0)`, recomputed group by group from §4.5 and compared with `G_R`, with `G_Q = 0`;
- the reconstruction circuit, built and counted at `n0 = 2^16 + 3` and `n0 = 100,000`.

`test_rdec` (§4.1) also counts the low decoders `RDEC(2^λ − 1)` of the listed split-download points with
`2^λ − 1 ≤ 5·10^5`.

**Listed split-download points.** Each one is `n0_Y = 10^k − a·n_X` for a composition of part C, for
`k = 9, …, 24` and `σ ∈ {1.1, 2}`: 32 points in all. `sd_listed_n0()` lists them, and mode `size` prints them.

# Part C. Compositions: finite differences ⊕ split download (rules §5.3)

The native points of this submission are the 30 finite-difference points of part A and the 32 split-download points
of part B. A nominated direct sum `(X, a, Y, b)` of two of them is scored by the board with rules §5.3 (exact costs
from the native values; the reference circuits `D`, `E` and `M` route the index, and the board's selection rule
picks `Sel`). Both parts are perfect, so every such sum is valid (`ε_p,X + ε_p,Y = 0`). Part C proves nothing new
about circuits. It defines which sums are nominated, and shows why they are useful.

**Why mix.**
- A finite-difference point stores `S/n0 = 2^m/C(m, D) ≥ 3.66` times its data, with server work `W/n0` as low as
  `0.145` (`(11, 5)`: `W/n0 = 2,195,467 / 15,138,816`).
- Split download stores `1/2` per data bit with `W/n0 ≈ 1/2`.

Giving the first a fraction of the index range and the second the rest interpolates between them. Among the listed
FD points, `(11, 5)` gives the largest work saving per unit of extra storage:
`(1/2 − 0.145) / (4.43 − 1/2) ≈ 0.090`.

**Nominations (`mix_choice`, `nominations_detail`).** For `n = 10^k` and `σ ∈ {1.1, 2}`, the search runs over every
FD listed point `X` with `n_X < n`:
- take the largest `a ≥ 1` with `n − a·n_X ≥ 2` such that the sum `(X, a, Y, 1)` with
  `Y = SD(n0_Y = n − a·n_X)` has `max_j S_j ≤ σn`, where `S_j = a·S_X + S_{Y,j}`;
- this is found by binary search, because `S_j` increases with `a`: one more copy of `X` adds `S_X = w·2^m > n_X`,
  while `S_{Y,j}` falls by at most `⌈n_X/2⌉ + 1`.

It keeps the `X` with the least `max_j W_j`, ties broken by `max_j S_j` and then by id, and nominates the sum. The
FD sums of part A (`σ = 4, 16, 64`, cap) stay nominated, so there are at most 6 nominations per grid size (rules §5.3
allows 8). The coverage is `a·n_X + n0_Y = n` exactly. `X` is block-aligned (`S_X = w·2^m`), and `Y` comes last,
so the storage formula of rules §5.3 is exact.

**The `σ = 2` composition at `n = 10^9`, `(X, a, Y, b) = ((11, 5), 25, SD(621,529,600), 1)`** (the scored candidate
of my submission `66f0fd72`). Here
`25·15,138,816 + 621,529,600 = 10^9`.

The native values:
- `X = (11, 5)`, both servers identical: `S = 67,108,864`, `R = B = 67`, `U = C_a = 2,195,456`, `G_A = C_q = 11`,
  `G_P = 167,772,160` (`Z(11, 5) = 5,120`), `G_Q = 2,840`, `G_R = 6,586,980`.
- `Y = SD(621,529,600)`: `S_1 = S_2 = 310,764,800`, `R_j = B_j = 9,484`, `U_j = C_a,j = 310,764,800`,
  `G_A = G_P = C_q = 0`, `G_Q = 0`, `G_R = RSEL(621,529,600) = 1,243,130,369`.

Per server, by rules §5.3:
- `S_j = 25·67,108,864 + 310,764,800 = 1,988,486,400` (`≤ 2n`);
- `W_j = 25·(67w + 11) + 9,484w = 54,886,675 + 310,771,712 = 365,658,387`;
- `C_j = (11 + 0) + 25·2,195,456 + 310,764,800 = 365,651,211`;
- `P_j = S_j + 25·167,772,160 = 6,182,790,400`.

`L` is computed from rules §5.3:
- the native client counts: `G_Q,X + G_Q,Y = 2,840 + 0`;
- the index routing: `D(n, n_X) = 157`, `E(n, 25·n_X) = 27`, `D(n, n_Y) = 60`;
- the selections: `Sel(X, 25) = min(G_R + 3·24·(C_a,1 + C_a,2), 25·G_R + 3·24) = 164,674,572`, and
  `Sel(Y, 1) = G_R,Y = 1,243,130,369`;
- the final 3 gates.

That gives `L = 1,407,808,028`. The protected checker computes the same five values.

    W = 365,658,387    S = 1,988,486,400    C = 365,651,211    L = 1,407,808,028    P = 6,182,790,400.

**The other composition at `n = 10^9`.** For `σ = 1.1`, the sum `((11, 5), 10, SD(848,611,840), 1)` has
`W = 446,267,502` and `S = 1,095,394,560 ≤ 1.1n`.

**Nominations at other sizes** (mode `size` prints all of them exactly):

| `k` | `σ` | `(X, a, Y)` | `W/n` | `S/n` |
|---:|---:|---|---:|---:|
| 9 | 1.1 | ((11,5), 10, SD(848,611,840)) | 0.4463 | 1.0954 |
| 9 | 2 | ((11,5), 25, SD(621,529,600)) | 0.3657 | 1.9885 |
| 10 | 1.1 | ((11,5), 100, SD(8,486,118,400)) | 0.4463 | 1.0954 |
| 10 | 2 | ((11,5), 251, SD(6,200,157,184)) | 0.3651 | 1.9944 |
| 12 | 1.1 | ((11,5), 10,077, SD(847,446,151,168)) | 0.4458 | 1.1000 |
| 12 | 2 | ((11,5), 25,193, SD(618,607,808,512)) | 0.3646 | 2.0000 |

**Comparison.** Within `S ≤ 2n` the previous best server work at `n = 10^9` was split download alone
(`W = 500,006,912`, my submission `624c8f03`). The composition lowers it by 26.9% at `σ = 2` and by 10.7% at
`σ = 1.1`. No single scheme of my earlier submissions reaches these points: FD needs `S ≥ 3.66n`, and the XOR-table
schemes have `W ≥ 0.67n` at `S ≤ 2.7n`.
