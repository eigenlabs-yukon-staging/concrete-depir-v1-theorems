# Theorem: two-server PIR from a grouped cubic client with group-aligned precomputed servers (exact costs; instances at $n = 10^{9}$)

This proof accompanies `costs.py` (same folder) and is written against the challenge rules, revision 6.4. Section numbers
of the rules are written "rules §x". Everything needed to check the claims is in this file and in `costs.py`.

**Notation.** $w = 32768$ is the block size. $\binom{a}{b}$ is the binomial coefficient. $[N] = \{0, \dots, N-1\}$.
`width(N)` $= (N-1)$`.bit_length()`. All arithmetic on bits is over $\mathbb{F}_2$; $\oplus$ is XOR. For a chunk width
$u$, $\mathrm{nonsingle}(u) = 2^u - 1 - u$ is the number of subsets with at least two elements.

## 0. Theorem

**Theorem.** The claim is solely for the twelve listed tuples, mode=sheet, b=2^e, (h,e,c) in {(16,7,c): c=7,13,15,17} union {(30,6,c): c=4,5,6,7,8,9,13} union {(58,5,5)}.
All satisfy the following conditions. The table-mode formulas and any other parameters describe the
algorithm or test cases only and are outside the theorem.

- Put b = 2^e, m = hb and n₀ = binom(h,3) b³.
- `classes(b, c)` = the cut of $b$ letters into $c$ chunks of widths $\lfloor b/c \rfloor + 1$ ($b \bmod c$ of them) and
  $\lfloor b/c \rfloor$ (the rest), with $\lfloor b/c \rfloor \ge 2$;
- the striped layout of §4.1 (`Layout(w)` filled as in `table_side` / `sheet_side`) satisfies `layout.static == 0` and
  `layout.low <= floor(b/c) - 1`.

Then the scheme of §1 is a two-server PIR scheme for $n_0$-bit databases with **perfect
correctness** ($\varepsilon_c = 0$) and **perfect privacy** ($\varepsilon_p = 0$), with identical servers $j = 1, 2$ and

| Quantity | `mode = table` | `mode = sheet` |
|---|---|---|
| $S_j$ | $\sum_{\text{tiles}} (h-2)b \cdot 2^{u_A + u_B} = (h-2) b \binom{h}{2} \sum_{(u_1,\mu_1),(u_2,\mu_2)} \mu_1 \mu_2 2^{u_1+u_2}$ | $2 b^2 \binom{h}{3} \sum_{(u,\mu)} \mu 2^u$ |
| $R_j = B_j$ | `layout.dynamic` (§4.1) | `layout.dynamic` |
| $U_j$ | $w R_j$ | $w R_j$ |
| $G_{A,j}$ | $\mathrm{sel} + (h-1)c\,\mathrm{dec}(\ell) + (T\cdot(h-2)b - m) + (m-2)$ | $\mathrm{sel} + G_{\mathrm{flags}} + G_{\mathrm{acc}} + G_{\mathrm{prod}} + (N_{\mathrm{con}} - m) + (m-2)$ |
| $G_{P,j}$ | $m\binom{h-1}{2} z^2 + \binom{h}{2} b^2 (h-2) z$ | $2b^2 \sum_{k=2}^{h-1} \binom{k}{2} \sum_{(u,\mu)} \mu\,\mathrm{nonsingle}(u)$ |
| $C_{q,j}$, $C_{a,j}$ | $m-1$, $m$ | $m-1$, $m$ |
| $G_Q$ | procedure-defined: the gates of the circuit `Query(h, b)` builds (§4.3) | same |
| $G_R$ | $3m - 1$ | $3m - 1$ |

where $(u, \mu)$ runs over `classes(b, c)` (width, multiplicity), $T = \binom{h}{2} c^2$ is the number of tiles,
$z = \sum_{(u,\mu)} \mu\,\mathrm{nonsingle}(u)$, $\ell$ = `layout.low`, $\mathrm{dec}(p) = 0$ for $p \le 1$ and
$2^{p+1} - 4$ for $p \ge 2$, $\mathrm{sel}$ = `layout.logic` (§4.1), and for sheets
$G_{\mathrm{flags}} = \sum_{g=0}^{h-1} c\,\mathrm{dec}(\ell_g)$ with $\ell_g$ the largest `low` of the stripes of the
rows of lengths $\binom{h-1-g}{2} b^2$ and $\binom{g}{2} b^2$ (0 if neither has a partial stripe),
$G_{\mathrm{acc}} = 2b^2(c\binom{h}{3} - \binom{h-1}{2})$, $G_{\mathrm{prod}} = b^2(3\binom{h-2}{2} + 3(h-2))$,
$N_{\mathrm{con}} = b^2(2\binom{h-2}{2} + 3(h-2))$. The scored costs are $W = wR_1 + G_{A,1}$, $S = S_1$,
$C = 2m - 1$, $L = G_Q + 3m - 1$, $P = S_1 + G_{P,1}$. Every quantity except $G_Q$ is a closed form, evaluated by
`table_side` / `sheet_side` / `point()` in `costs.py`; $G_Q$ is procedure-defined and `costs.py` builds the whole
query circuit and counts its gates at every listed point. $G_R$ is a closed form and `costs.py` also builds the
reconstruction circuit at every listed point and checks that it has exactly $3m-1$ gates.

The listed native points of this package are in §5; each is an instance of the theorem.

## 1. The scheme

### 1.1 Index encoding
The $m$ variables are cut into $h$ groups of $b$: variable $v$ is in group $\lfloor v/b \rfloor$ with letter $v \bmod b$.
An index $i \in [n_0]$ is read on `width(n_0)` wires, LSB first. Its low $3e$ bits are three letters
$\ell_0, \ell_1, \ell_2$ (in this order, $\ell_0$ lowest); the remaining bits are a colex rank
$r = \lfloor i / b^3 \rfloor \in [\binom{h}{3}]$ of a group triple $g_2 < g_1 < g_0$,
$r = \binom{g_0}{3} + \binom{g_1}{2} + g_2$. Role $\rho \in \{0,1,2\}$ is played by group $g_\rho$ with letter
$\ell_\rho$. The index names the variable triple $T(i) = \{g_\rho b + \ell_\rho\}_{\rho}$ and $E(i) = 1_{T(i)} \in \{0,1\}^m$
(weight 3). Every triple with one variable in each of three distinct groups is $T(i)$ for exactly one $i$.

### 1.2 The polynomial
$F(X) = \bigoplus_{i \in [n_0]} x_i \prod_{t \in T(i)} X_t$, a cubic over $\mathbb{F}_2$ in $m$ variables. Its
gradient is $\partial_t F(X) = \bigoplus_{\{t,u,v\} = T(i)} x_i X_u X_v$.

### 1.3 Query, answers, reconstruction
- **Query.** The client draws coins $Y_1, \dots, Y_{m-1}$ uniformly, sends $q_1 = (Y_1..Y_{m-1})$ to server 1 and
  $q_2 = (Y_t \oplus E_t)_{t=1..m-1}$ to server 2, and keeps $E = E(i)$.
- **Completion.** Server 1 sets $y_0 = \bigoplus_{t \ge 1} q_{1,t}$, server 2 sets $z_0 = 1 \oplus \bigoplus_{t \ge 1} q_{2,t}$
  (the last of these XORs is an XNOR on server 2), and each uses the completed vector $y = (y_0, q)$.
- **Answer.** Each server returns $a_j = \nabla F(y) \in \{0,1\}^m$, computed from its stored tables (§1.4).
- **Reconstruction.** The client outputs $\bigoplus_t E_t \wedge (a_{1,t} \oplus a_{2,t})$.

### 1.4 The servers' data structures and answer circuits
Each group is cut into $c$ chunks by `classes(b, c)` (wider chunks first). The symbols of a chunk $A$ are the completed
query bits $y_A$.

**`table` mode.** For every pair of groups $g_1 < g_2$ and chunks $A \subset G_{g_1}$, $B \subset G_{g_2}$ there is a
tile: a table with $2^{|A|+|B|}$ rows, one per subset pair $(U \subseteq A, V \subseteq B)$ (row label = the
key bits $y_A y_B$, $A$ first, LSB first), and one column per target $t \notin G_{g_1} \cup G_{g_2}$, holding
$\mathrm{rect}(t, U, V) = \bigoplus_{u \in U, v \in V} x_{\{t,u,v\}}$. The server reads, in every tile, the row selected by
$y_A y_B$ (§4.1) and XORs it into the answer: $a_t = \bigoplus_{\text{tiles}} \mathrm{row}_t$.

**`sheet` mode.** For every chunk $A \subset G_g$ there is a low sheet with one column per pair $(a, z)$ with
$g < g(a) < g(z)$ and a high sheet with one column per pair with $g(a) < g(z) < g$; row $U \subseteq A$ holds
$\mathrm{star}((a,z), U) = \bigoplus_{u \in U} x_{\{u,a,z\}}$. The server reads the row selected by $y_A$ in both sheets of
every chunk, XORs the low-sheet values into $\mathrm{Lo}[a,z]$ and the high-sheet values into $\mathrm{Hi}[a,z]$, and then, for
every pair $a < z$ in different groups, XORs $y_a \wedge \mathrm{Lo}[a,z]$ into $a_z$ and
$y_z \wedge (\mathrm{Lo}[a,z] \oplus \mathrm{Hi}[a,z])$ into $a_a$ (gates with a constant-0 input fold away).

**Preprocessing** builds every stored bit from the database bits with XOR gates, memoised: $\mathrm{star}(p, U)$ is
$\mathrm{star}(p, U \setminus \{\max\}) \oplus x$ (one XOR for $|U| \ge 2$; a single database bit for $|U| = 1$; 0 for
$U = \emptyset$), and $\mathrm{rect}(t, U, V) = \mathrm{rect}(t, U \setminus \{\max\}, V) \oplus \mathrm{star}((t, \max U), V)$ for
$|U| \ge 2$, $\mathrm{star}((t, u), V)$ for $U = \{u\}$. Identical gates are built once (the builder merges a gate with
the same table and inputs).

## 2. Correctness ($\varepsilon_c = 0$)

**Lemma 2.1.** $z = y \oplus E(i)$ on all $m$ coordinates. *Proof.* For $t \ge 1$ by definition. $E(i)$ has weight 3, so
$\bigoplus_{t \ge 1} E_t = 1 \oplus E_0$ and $z_0 = 1 \oplus \bigoplus_{t\ge1}(y_t \oplus E_t) = y_0 \oplus E_0$. $\square$

**Lemma 2.2 (servers compute the gradient).** In `table` mode, the tiles not touching $g(t)$ are exactly the chunk
pairs covering the pairs $\{u,v\}$ with $g(u) < g(v)$, both $\ne g(t)$; the row selected by $(y_A, y_B)$ holds
$\mathrm{rect}(t, \{u \in A: y_u = 1\}, \{v \in B : y_v = 1\}) = \bigoplus_{u \in A, v \in B} x_{\{t,u,v\}} y_u y_v$, so the XOR
over tiles is $\partial_t F(y)$. In `sheet` mode, $\mathrm{Lo}[a,z] = \bigoplus_{g(u) < g(a)} x_{\{u,a,z\}} y_u$ and
$\mathrm{Hi}[a,z] = \bigoplus_{g(u) > g(z)} x_{\{a,z,u\}} y_u$. A monomial $\{u, v, t\}$ of $\partial_t F$ with $t$ the largest
group is collected by $y_a \wedge \mathrm{Lo}[a, t]$ ($a$ the middle one); with $t$ the middle group by
$y_z \wedge \mathrm{Lo}[t, z]$; with $t$ the smallest by $y_z \wedge \mathrm{Hi}[t, z]$; each exactly once. $\square$

**Theorem 2.3.** For every $x$, $i$ and coins, the output is $x_i$. *Proof.* By linearity in $x$ it suffices to take
one monomial $S$ (a triple in three groups) and show $\bigoplus_{t \in T} (\partial_t M_S(y) \oplus \partial_t M_S(y \oplus 1_T)) = [S = T]$
with $T = T(i)$. If $|S \cap T| \le 1$ every term vanishes or the two evaluations agree. If $S \cap T = \{a, b\}$,
$S = \{a,b,u\}$: both $t = a$ and $t = b$ give $y_u$, and they cancel. If $S = T = \{a,b,c\}$: each $t$ gives
$y_u y_v \oplus (y_u \oplus 1)(y_v \oplus 1) = y_u \oplus y_v \oplus 1$, and the three sum to 1. With Lemmas 2.1 and 2.2 the
client outputs $x_i$ with probability 1. $\square$

## 3. Privacy ($\varepsilon_p = 0$)

Server 1 receives $q_1$, uniform on $\{0,1\}^{m-1}$ for every $i$. Server 2 receives $q_1 \oplus E(i)_{1..m-1}$, the image of
a uniform vector under a fixed bijection, hence also uniform for every $i$. A server's structure and coins do not
depend on $i$, and its reads and answer are computed from its structure and query, so each server's view has the same
distribution for every index: the statistical distance is 0. $\square$

## 4. Exact costs

### 4.1 Striped layout, reads and selection (`stripes`, `Layout`, `read_rows`, `select`, `hot_flags`)
A table with rows of `length` columns and $2^{\text{bits}}$ rows is cut by `stripes(length, bits, w)`: $\lfloor$length$/w\rfloor$
full stripes of $w$ columns with `low = 0`, then the remainder in power-of-two stripes $s$, largest first, each with
`low` $= \min(\text{bits}, \mathrm{width}(w/s))$. A stripe of $s$ columns packs $2^{\text{low}}$ consecutive rows into one
block of $s\,2^{\text{low}}$ bits. `Layout.add` adds the storage `length`$\cdot 2^{\text{bits}}$ per table; a stripe with
$s\,2^{\text{low}} = w$ is one dynamic read per table (address = the key bits above the low ones); otherwise it would be a
static suffix (`layout.static`), which the theorem excludes. So every read is a whole block ($B = R$), $R$ =
`layout.dynamic`. Each column of a stripe with `low` $\ge 1$ is selected from the $2^{\text{low}}$ legs (rows) of the block:
for `low` = 1 by $(\neg k_0 \wedge \mathrm{leg}_0) \oplus (k_0 \wedge \mathrm{leg}_1)$ (3 gates), for `low` $\ge 2$ by
$\bigoplus_v \mathrm{flag}_v \wedge \mathrm{leg}_v$ ($2^{\text{low}}$ ANDs and $2^{\text{low}} - 1$ XORs), where the flags are the one-hot
decoder `hot_flags` of the low key bits: four two-input gates $[k_0 k_1 = v]$, then for each further bit $p$ the
$2^{p+1}$ gates $\mathrm{flag} \wedge \neg k_p$, $\mathrm{flag} \wedge k_p$ ($\mathrm{dec}(p) = 2^{p+1} - 4$ gates, no NOT). Hence
$\mathrm{sel}$ = `layout.logic` $= \sum_{\text{stripes}} s\,(2^{\text{low}+1} - 1)$ (stripes with `low` = 0 need none). The low key
bits are the first `low` symbols of one chunk ($A$ for tiles, the sheet's own chunk); since `low` $\le \lfloor b/c\rfloor - 1$
is below every key width, the flags of one chunk are shared by all its tables and stripes (identical gates merge), and
a smaller `low` uses a prefix of the same decoder. Decoders: `table` mode, one per chunk of groups $0..h-2$ (the
first chunks of tiles), $(h-1)c\,\mathrm{dec}(\ell)$; `sheet` mode, one per chunk, $c\,\mathrm{dec}(\ell_g)$ in group $g$.

### 4.2 Server and preprocessing counts
- **Storage, reads, used bits** as in §4.1. $U_j = wR_j$: every read is a whole block and every wire of it feeds a
  selection gate or an XOR. Every stored block is the block of some address value, so every stored bit is read on
  some execution (small_case_test checks also that every read position holds a non-constant stored bit in some
  readable block).
- **`table` $G_A$.** Selection and decoders as in §4.1; each target $t$ receives one value from each of the
  $\binom{h-1}{2}c^2$ tiles not touching its group, folded from 0: $T(h-2)b - m$ XORs in total; the completion
  $y_0$ costs $m-2$ gates. Sum: the formula of §0.
- **`sheet` $G_A$.** Selection and decoders as in §4.1. The low sheets of all chunks hold $c\binom{h}{3}b^2$ entries for
  the $\binom{h-1}{2}b^2$ non-empty slots $\mathrm{Lo}[a,z]$ ($g(a) \ge 1$), and likewise for $\mathrm{Hi}$: $G_{\mathrm{acc}}$ XORs.
  Pairs $(a,z)$ with $0 < g(a) < g(z) < h-1$ have both $\mathrm{Lo}$ and $\mathrm{Hi}$ (3 gates: $\mathrm{Lo} \oplus \mathrm{Hi}$ and two
  ANDs; 2 contributions), with $0 < g(a)$, $g(z) = h-1$ only $\mathrm{Lo}$ (2 ANDs, 2 contributions), with $g(a) = 0$,
  $g(z) < h-1$ only $\mathrm{Hi}$ (1 AND, 1 contribution), with $g(a) = 0, g(z) = h-1$ none: $G_{\mathrm{prod}}$ gates and
  $N_{\mathrm{con}}$ contributions, folded into $m$ outputs with $N_{\mathrm{con}} - m$ XORs; plus $m-2$ for the completion.
- **`table` $G_P$.** A star over a chunk $B$ for a cross-group pair $\{t, u\}$ costs one XOR per subset of $B$ with at
  least two elements, and the stars for $(t,u)$ and $(u,t)$ are the same gates: $\binom{h}{2} b^2 (h-2) z$. A rectangle with
  $|U| \ge 2$ and $|V| = 1$ is the same chain of gates as a star (merged), one with $|U|, |V| \ge 2$ costs one XOR:
  $m\binom{h-1}{2} z^2$ over targets and chunk pairs of two other groups.
- **`sheet` $G_P$.** Each sheet of $\binom{k}{2}b^2$ columns over a chunk of width $u$ costs $\mathrm{nonsingle}(u)$ XORs per
  column ($k = h-1-g$ for low sheets and $k = g$ for high sheets; $\sum_k$ as in §0).
- **Messages.** $C_q = m-1$ query bits, $C_a = m$ answer bits.

These closed forms are evaluated by `table_side` / `sheet_side`. small_case_test builds the **whole** preprocessing
circuit and both servers' **whole** answer circuits (`Servers`, the procedure of §1.4 with the selection of §4.1) at
small parameters in both modes and checks that the measured $S, R, B, U, G_A, G_P, C_q, C_a$ equal the closed forms
(§6).

### 4.3 The client query circuit (procedure-defined $G_Q$, `Query(h, b)`)
`Query(h, b)` builds, with the challenge's `Circuit` builder:

```
rank bits  <- index bits [3e ..);  letters l0, l1, l2 <- index bits [0 .. 3e) in blocks of e
flags      <- build_flags(h): triple_digits_clean (digits g0-2, g1-1, g2 of the rank),
              decode_clean of each digit (one-hot flags [group g plays role rho]),
              finalize_rank_circuit: if C(h,3) <= SWEEP_LIMIT (270000): sweep_exact_valid over all valid ranks
                                     (and prune_odc_valid if C(h,3) <= PRUNE_LIMIT (50000)); else absorb,
              then the rewrite stages FLAG_REWRITES[h], if listed
copy the finalized flag circuit onto the rank bits
(low, high) <- square_split(b) = (2^floor(e/2), b / 2^floor(e/2))
for each role rho: lo_rho <- decode_clean(low bits of l_rho, low); hi_rho <- decode_clean(high bits of l_rho, high)
for each group g:
    if g can play one role rho:  s_j <- flag AND lo_rho[j];  E[g b + j + low k] <- hi_rho[k] AND s_j
    else: LO_j <- OR over its roles of (flag AND lo_rho[j]); HI_k <- OR of (flag AND hi_rho[k]);
          E[g b + j + low k] <- HI_k AND LO_j
q2[t] <- Y[t] XOR E[t]  (t = 1 .. m-1)
absorb_nots: rebuild with every NOT absorbed into its consuming gates
G_Q = number of gates feeding q2 or E
```

It computes $E(i)$ and $q_2 = Y \oplus E(i)_{1..m-1}$ on every valid index (small_case_test checks this on every index
and both values of every coin at small parameters, and checks the flag circuit on every rank at every listed $h$ with
$\binom{h}{3} \le 50{,}000$). The
circuit has no NOT gate. `point()` builds it at every listed point and uses its gate count as $G_Q$.

**Rewrite stages.** At every listed $h$ the finalized flag circuit is then rewritten by the fixed stages `FLAG_REWRITES[h]` in `costs.py` (`rewrite_gates`: each listed gate is replaced by a constant, by one of its own inputs, or by an existing wire that does not depend on it, possibly negated; the copy is built from the outputs in dependency order and NOTs are absorbed; a stage's gate and wire ids refer to the circuit the previous stage produced):

| $h$ | stage | gate replacements |
|---:|---:|---|
| 16 | 1 | 38 $\to$ wire 7 |
| 16 | 2 | 41 $\to$ wire 18 |
| 16 | 3 | 82 $\to$ wire 7 |
| 16 | 4 | 68 $\to$ wire 15 |
| 16 | 5 | 93 $\to$ wire 7 |
| 30 | 1 | 38 $\to$ wire 7 |
| 30 | 2 | 21 $\to$ wire 10 |
| 30 | 3 | 75 $\to$ wire 7 |
| 30 | 4 | 47 $\to$ wire 21 |
| 30 | 5 | 186 $\to$ NOT wire 63 |
| 58 | 1 | 61 $\to$ wire 13 |
| 58 | 2 | 64 $\to$ wire 26 |
| 58 | 3 | 80 $\to$ wire 31 |
| 58 | 4 | 67 $\to$ wire 29 |
| 58 | 5 | 209 $\to$ wire 223 |
| 58 | 6 | 185 $\to$ wire 58 |
| 58 | 7 | 379 $\to$ wire 102 |

Each rewrite leaves every group-role flag unchanged on **every** valid rank $r \in [\binom{h}{3}]$. For $\binom{h}{3} \le 50{,}000$ `small_case_test` checks the rewritten flag circuit against the reference unranking on every rank (§7 item 1); for every listed $h$ the mode `{"mode": "verify_rewrites", "k": 9}` compares the circuits before and after on all ranks (in chunks of $2^{20}$; minutes to an hour at the largest $h$, so it is not one of the timed initial runs). Each listed gate is removable, and the stages remove the gates that the full-standard scan (§6) finds.


### 4.4 The reconstruction circuit ($G_R = 3m - 1$)
`build_recon`: $m$ XORs $a_{1,t} \oplus a_{2,t}$, $m$ ANDs with $E_t$, and $m-1$ XORs folding the products from 0.
`point()` builds it at every listed point and asserts $3m-1$ gates.

## 5. Listed instances of the theorem (at $n = 10^{9}$)

All points are perfect ($\varepsilon_c = \varepsilon_p = 0$) and the two servers are identical. Columns: $(h, b, c)$,
$n_0$, $S_j$, $R_j = B_j$ ($U_j = wR_j$), $G_{A,j}$, $G_{P,j}$, $C_q / C_a$, $G_Q$, $G_R$.

| id | $h$ | $b$ | $c$ | $n_0$ | $S$ | $R$ | $G_A$ | $G_P$ | $C_q / C_a$ | $G_Q$ | $G_R$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `sheet-h16-b128-c7` | 16 | 128 | 7 | 1,174,405,120 | 43,293,270,343,680 | 3,976 | 139,345,918 | 43,290,793,082,880 | 2,047 / 2,048 | 6,074 | 6,143 |
| `sheet-h16-b128-c13` | 16 | 128 | 13 | 1,174,405,120 | 225,485,783,040 | 7,384 | 254,164,990 | 222,898,421,760 | 2,047 / 2,048 | 6,074 | 6,143 |
| `sheet-h16-b128-c15` | 16 | 128 | 15 | 1,174,405,120 | 108,045,271,040 | 8,520 | 292,438,014 | 105,421,209,600 | 2,047 / 2,048 | 6,074 | 6,143 |
| `sheet-h16-b128-c17` | 16 | 128 | 17 | 1,174,405,120 | 61,069,066,240 | 9,656 | 330,711,038 | 58,408,304,640 | 2,047 / 2,048 | 6,074 | 6,143 |
| `sheet-h30-b64-c4` | 30 | 64 | 4 | 1,064,304,640 | 8,718,783,610,880 | 4,312 | 158,196,638 | 8,716,521,963,520 | 1,919 / 1,920 | 6,595 | 5,759 |
| `sheet-h30-b64-c5` | 30 | 64 | 5 | 1,064,304,640 | 1,226,078,945,280 | 5,390 | 196,469,894 | 1,223,784,038,400 | 1,919 / 1,920 | 6,595 | 5,759 |
| `sheet-h30-b64-c6` | 30 | 64 | 6 | 1,064,304,640 | 340,577,484,800 | 6,468 | 234,743,150 | 338,249,318,400 | 1,919 / 1,920 | 6,595 | 5,759 |
| `sheet-h30-b64-c7` | 30 | 64 | 7 | 1,064,304,640 | 136,230,993,920 | 7,546 | 273,016,406 | 133,869,568,000 | 1,919 / 1,920 | 6,595 | 5,759 |
| `sheet-h30-b64-c8` | 30 | 64 | 8 | 1,064,304,640 | 68,115,496,960 | 8,624 | 311,289,662 | 65,720,811,520 | 1,919 / 1,920 | 6,595 | 5,759 |
| `sheet-h30-b64-c9` | 30 | 64 | 9 | 1,064,304,640 | 42,572,185,600 | 9,702 | 349,562,918 | 40,144,240,640 | 1,919 / 1,920 | 6,595 | 5,759 |
| `sheet-h30-b64-c13` | 30 | 64 | 13 | 1,064,304,640 | 13,303,808,000 | 14,014 | 502,655,942 | 10,742,824,960 | 1,919 / 1,920 | 6,595 | 5,759 |
| `sheet-h58-b32-c5` | 58 | 32 | 5 | 1,011,089,408 | 28,310,503,424 | 10,810 | 407,034,934 | 25,972,359,168 | 1,855 / 1,856 | 7,965 | 5,567 |

Candidates at $n = 10^{9}$ (rules §5.1 / §5.2, exact):

| id | conversion | $W$ | $S$ | $C$ | $L$ | $P$ |
|---|---|---:|---:|---:|---:|---:|
| `sheet-h16-b128-c7` | pad | 269,631,486 | 43,293,270,343,680 | 4,095 | 12,217 | 86,584,063,426,560 |
| `sheet-h16-b128-c13` | pad | 496,123,902 | 225,485,783,040 | 4,095 | 12,217 | 448,384,204,800 |
| `sheet-h16-b128-c15` | pad | 571,621,374 | 108,045,271,040 | 4,095 | 12,217 | 213,466,480,640 |
| `sheet-h16-b128-c17` | pad | 647,118,846 | 61,069,066,240 | 4,095 | 12,217 | 119,477,370,880 |
| `sheet-h30-b64-c4` | pad | 299,492,254 | 8,718,783,610,880 | 3,839 | 12,354 | 17,435,305,574,400 |
| `sheet-h30-b64-c5` | pad | 373,089,414 | 1,226,078,945,280 | 3,839 | 12,354 | 2,449,862,983,680 |
| `sheet-h30-b64-c6` | pad | 446,686,574 | 340,577,484,800 | 3,839 | 12,354 | 678,826,803,200 |
| `sheet-h30-b64-c7` | pad | 520,283,734 | 136,230,993,920 | 3,839 | 12,354 | 270,100,561,920 |
| `sheet-h30-b64-c8` | pad | 593,880,894 | 68,115,496,960 | 3,839 | 12,354 | 133,836,308,480 |
| `sheet-h30-b64-c9` | pad | 667,478,054 | 42,572,185,600 | 3,839 | 12,354 | 82,716,426,240 |
| `sheet-h30-b64-c13` | pad | 961,866,694 | 13,303,808,000 | 3,839 | 12,354 | 24,046,632,960 |
| `sheet-h58-b32-c5` | pad | 761,257,014 | 28,310,503,424 | 3,711 | 13,532 | 54,282,862,592 |

The smallest $W \cdot L$ is 3,294,087,864,462 (`sheet-h16-b128-c7`) and the smallest $W \cdot C$ is 1,104,140,935,170
(`sheet-h16-b128-c7`).

## 6. No padding (rules §5)

**Scope.** Only the twelve sheet instances in §§0 and 5 are claimed. Other parameter values and the table algorithm are test and construction details. Query gates depend only on h and b and were scanned for each of the three listed pairs. The comparisons below treat all four circuits.

1. **Stored bits.** Every stored block is the block of some address value of its read; every read is dynamic (the
   theorem excludes a static suffix), and the low key bits of a partial stripe never cover a whole chunk mask
   (`layout.low` $\le \lfloor b/c \rfloor - 1$), so no read wire is constant on every execution. The only constant stored
   rows are the empty-subset rows ($U = \emptyset$ or $V = \emptyset$), which are read when the key selects them and then
   feed a selection gate or XOR; they keep later rows within their blocks.
2. **Message bits.** $q_1$ and $q_2$ are uniform and independent coordinates, never equal to each other on every
   execution; every answer bit $a_t$ is used by the reconstruction when $t \in T(i)$.
3. **Gates.** *Client query circuit:* at every listed $(h, b)$ the whole circuit (all outputs $q_2$ and $E$) was scanned
   for single-gate replacements by $\{0, 1, a, \neg a, b, \neg b\}$ and, in full mode, by **any** existing wire that does not
   depend on the gate, or its negation (table below). For each gate and replacement the scan
   finds a valid execution (index $< n_0$, arbitrary coins) on which the replacement changes an output, by evaluating the
   flip of the gate on that execution exactly; one such execution proves the gate is not removable by that replacement on
   the whole domain. No gate and replacement was left without a witness. The circuit has no NOT gate. The flag circuit is
   moreover checked by small_case_test: no gate is constant or equal to another wire (up to negation) on the valid ranks.
   The certificate files and re-check commands are listed in §6.6. The full-mode scan keeps, for every gate, the set of wires (and polarities) not yet refuted: it is initialised on an
   execution batch on which the gate's flip changes an output on every execution (by hashing the value columns), and
   every later batch removes each wire that differs from the gate on an execution where the flip is observable. Batches
   mix random ranks with fixed-rank batches (every group in every role), on which every gate outside the flag
   circuit is fully observable; an empty set for every gate (column 'full, non-flag gates') is a proof.

   | $(h, b)$ | flag path | gates ($G_Q$) | restricted: executions | NOT gates | restricted: left | full: executions | full, non-flag gates: left | full, flag circuit: left |
   |---|---|---:|---:|---:|---:|---:|---:|---:|
   | (16, 128) | sweep + prune | 6,074 | 4,096 | 0 | 0 | 63,488 | 0 | 0 (every rank) |
   | (30, 64) | sweep + prune | 6,595 | 6,144 | 0 | 0 | 143,360 | 0 | 0 (every rank) |
   | (58, 32) | sweep + prune | 7,965 | 5,801 | 0 | 0 | 283,648 | 0 | 0 (every rank) |

   The challenge's `checkers/odc_scan.py` (`scan_circuit_odc`, all outputs, coins as declared), run on the same witness indices, in full mode (`full=True`), reports (16, 128): 4,096 indices, 0 constant / 0 input-wire / 0 other-wire / 0 absorbable-NOT; (30, 64): 6,144 indices, 0 constant / 0 input-wire / 0 other-wire / 0 absorbable-NOT; (58, 32): 5,801 indices, 0 constant / 0 input-wire / 0 other-wire / 0 absorbable-NOT.

   **Refutation certificate (whole built query circuit, real size).** `certificates/recheck.py odc-full H B N <track checkers/odc_scan.py>` runs the track's own scanner in full mode on the query circuit that `costs.py` builds at each listed shape $(h, b)$, with the full candidate set of rules §5 item 3: the constants $0, 1$, the gate's own inputs and their negations, and **every** existing wire that does not depend on the gate, and its negation. The executions are honest valid ones only: indices $i < n_0$ from a fixed-seed generator (`lanes_cover`, the first $N$ of them) and every coin assignment the scanner enumerates; the run is deterministic. Every (gate, candidate) pair is refuted by an output-level difference on one of these executions, and 0 pairs are left unrefuted (`results.json`). Since one honest execution on which a replacement changes an output proves that the replacement is not valid, this certifies single-gate irredundancy of the built query circuit (including its unranking subcircuit) on the whole domain at each listed shape, whether or not the set of executions is exhaustive. Conditions: the certificate is re-run from this submission (standard library plus the track's `odc_scan.py`), and any nonzero or unresolved count would void the claim.

   All scans in the table are of the circuits after the rewrite stages of §4.3.

**What is certified at the listed sizes.** (a) *Client query circuit, every gate, replacement by $0$, $1$, an input or its negation:* certified at every listed $(h, b)$ (columns 'restricted'): a found witness execution is a proof, so no unwitnessed pair means none exists. (b) *Client query circuit, replacement by any other existing wire or its negation (full standard):* for the gates outside the group-role flag circuit, column 'full, non-flag gates' (each such gate is compared with every wire of the circuit, flag wires included), certified (0 left) at every listed $(h, b)$; for flag-circuit gates against flag-circuit wires, column 'full, flag circuit' (the flag-level scan over every rank, after the rewrite stages of §4.3). The track's `odc_scan.py` in full mode on the whole circuit (above) also covers flag gates against all other wires. (c) Reconstruction, servers and preprocessing are covered at all twelve sheet points by the full comparison below.


   *Reconstruction:* for each gate a witness execution exists (database $x = 0$; $x = e_i$, the unit database at $i$, with
   coins $y_u = y_v$ for the two other variables of $T(i)$, which makes $a_{1,t} \oplus a_{2,t} = 1$ with $(a_{1,t}, a_{2,t}) = (0, 1)$
   if $y_u = y_v = 0$ and $(1, 0)$ if $y_u = y_v = 1$; and $t \notin T(i)$ with a database monomial $\{t, u, v\}$, $u \in T(i)$, $y_v = 1$,
   which makes $a_{1,t} \oplus a_{2,t} = 1$ while $E_t = 0$): these refute every replacement of the XOR, AND and fold gates, since
   the output is the XOR of the products.

   *Servers and preprocessing (every $h \ge 6$, $e \ge 2$, $\lfloor b/c \rfloor \ge 2$, `layout.low` $\le \lfloor b/c\rfloor - 1$;
   both modes; both servers).* The valid executions of a server are all pairs (database $x$, query
   $q \in \{0,1\}^{m-1}$). Three facts give the witnesses.

   - **(F1) Free coordinates.** For any prescribed values of $y$ on a set $P$ of at most $b + 3$ coordinates
     (including $y_0$ if $0 \in P$), some query realizes them on either server: set the coordinates of $P \setminus \{0\}$
     and fix the completion parity with a coordinate $f \notin P \cup \{0\}$ (one exists, since $m = hb \ge 6b$).
   - **(F2) One selected value is observable.** For a fixed query, every answer bit is a XOR of selected stored values,
     each multiplied by at most one query coordinate: `table`, $a_t = \bigoplus_{\text{tiles}} \mathrm{sel}_t$; `sheet`, $a_z$
     contains $y_a \wedge \mathrm{Lo}[a,z]$ and $a_a$ contains $y_z \wedge (\mathrm{Lo}[a,z] \oplus \mathrm{Hi}[a,z])$, with
     $\mathrm{Lo}, \mathrm{Hi}$ XORs of selected values. Hence a change of a single selected value of a column $(a,z)$ of a
     low (high) sheet flips $a_z$ when $y_a = 1$ ($a_a$ when $y_z = 1$), and a change of a single selected tile value in
     column $t$ flips $a_t$.
   - **(F3) Unit databases.** With $x = e_T$ (the single monomial $T$), a stored star $\mathrm{star}(p, U)$ equals
     $[T = p \cup \{u\},\ u \in U]$ and a stored rectangle $\mathrm{rect}(t, U, V)$ equals $[T = \{t,u,v\},\ u \in U, v \in V]$:
     only the columns of the tables that hold $T$ are non-zero. Since `low` $\le |A| - 1$ for every chunk $A$, the key of
     every table has a bit above its low bits: a **high-key** variable $u^\ast$ of $A$, for which all $2^{\text{low}}$ legs of
     a selected block are equal to $[u^\ast \in U]$ (= 1 when $y_{u^\ast} = 1$).

   With these, for every gate class below and every replacement in $\{0, 1, a, \neg a, b, \neg b\}$ there is an execution
   on which the replacement changes an answer bit. In each case the flip of the gate changes exactly one selected
   value (or one $\mathrm{Lo}/\mathrm{Hi}/$product term) on the stated query, so it is observable by F2, and the listed
   databases give the needed gate and input values (on each of them the gate's flip stays observable).

   1. **Preprocessing star XOR** $s = \mathrm{star}(p, U) = \mathrm{star}(p, U') \oplus x_{p \cup \{v\}}$, $U' = U \setminus \{v\}$,
      $|U| \ge 2$. Query: the key of the table holding $(p, U)$ selects row $U$ ($y_A = 1_U$), with the F2 factor set to 1
      (F1). In `sheet` mode $s$ is stored only at row $U$ of column $p$ and feeds only rows of larger subsets of the same
      column, which are not selected; in `table` mode the same gates serve $(t,u)$ and $(u,t)$, stored in two tiles whose
      keys are independent (different chunks), and the query selects only one of them ($y$ of the other first chunk set
      to 0). Databases: $x = 0$ ($s = a = b = 0$), $e_{p \cup \{v\}}$ ($s = 1, a = 0, b = 1$), $e_{p \cup \{u'\}}$ with
      $u' \in U'$ ($s = 1, a = 1, b = 0$). These refute 0 and $a$ (second), 1, $\neg a$ and $\neg b$ (first), and $b$ (third).
   2. **Preprocessing rectangle XOR** $r = \mathrm{rect}(t, U, V) = \mathrm{rect}(t, U', V) \oplus \mathrm{star}((t, u_{\max}), V)$,
      $|U|, |V| \ge 2$ (`table`). Query: row $(U, V)$ of tile $(A, B)$. Databases $0$, $e_{\{t, u_{\max}, v\}}$,
      $e_{\{t, u', v\}}$ ($u' \in U'$, $v \in V$), exactly as in 1.
   3. **Selection, low = 1**: $n_0 = \neg k_0 \wedge \ell_0$, $n_1 = k_0 \wedge \ell_1$, $o = n_0 \oplus n_1$ ($k_0$ the low key bit,
      $\ell_v$ the legs). Each of $n_0, n_1$ feeds only $o$, and $o$ is the selected value. With $x = 0$ all are 0; with a
      unit database at a high-key variable all legs are 1; $k_0$ is free (F1). The four combinations of $(k_0, \ell)$ refute
      all six replacements of each of the three gates.
   4. **Selection, low $\ge 2$**: $p_v = \mathrm{flag}_v \wedge \ell_v$ and the fold $o_j = o_{j-1} \oplus p_j$ ($o_0 = p_0$). Exactly
      one flag is 1 (the low key value $k$), so $o_j = [k \le j]\,\ell_k$, and a flip of any $p_v$ or $o_j$ flips the
      selected value. Key $k$ (free by F1) and databases $0$ / high-key unit refute: for $p_v$: 0 ($k = v$, legs 1), 1
      ($x = 0$), $a$ ($k = v$, $x = 0$), $\neg a$ ($k \ne v$), $b$ ($k \ne v$, legs 1), $\neg b$ ($x = 0$); for $o_j$: 0 ($k \le j$,
      legs 1), 1 ($x=0$), $a$ ($k = j$, legs 1), $\neg a$ ($x = 0$), $b$ ($k < j$, legs 1), $\neg b$ ($x = 0$).
   5. **Decoder `hot_flags`**: each gate is the indicator $G = [k_{0..p-1} = w]$ of a prefix of the low key bits, built
      as $[k_0 k_1 = w]$ from two key bits or as $G' \wedge [k_{p-1} = w_{p-1}]$ from its parent $G'$. A flip of $G$ changes
      exactly one flag, that of $v = w$ followed by the actual higher low bits of $k$ (its other descendants are 0 on
      both sides), so with all legs 1 (high-key unit database on one column, other columns of that chunk all 0) it
      flips one selected value. Flags shared by several tables or stripes of the chunk change only legs that are 0
      there. Replacements: 0 (prefix $= w$), 1 (prefix $\ne w$), $G'$ ($G' = 1$, $k_{p-1} \ne w_{p-1}$), $\neg G'$ ($G' = 0$),
      $k_{p-1}$ / $\neg k_{p-1}$ ($G' = 0$ with $k_{p-1} = 1$ / $0$); for the first level, all four values of $(k_0, k_1)$.
   6. **Accumulation XORs** (`sheet`: into $\mathrm{Lo}[a,z]$ / $\mathrm{Hi}[a,z]$ over the chunks; `table`: into $a_t$ over the
      tiles), $f_j = f_{j-1} \oplus s_j$: each flip changes $\mathrm{Lo}$/$\mathrm{Hi}$/$a_t$ once. The selected values $s_j$ come
      from different chunks, so unit databases at $\{u_j, a, z\}$ (resp. $\{t, u_j, v_j\}$) with keys selecting rows
      containing $u_j$ set them independently: all four values of $(f_{j-1}, s_j)$ occur, refuting all six replacements.
   7. **`sheet` combination**: $d = \mathrm{Lo} \oplus \mathrm{Hi}$ (feeds only $y_z \wedge d$), the ANDs $y_z \wedge d$,
      $y_a \wedge \mathrm{Lo}$, $y_z \wedge \mathrm{Lo}$, $y_z \wedge \mathrm{Hi}$ (each feeds one output fold), and the output folds.
      $\mathrm{Lo}$ (chunks below $g(a)$) and $\mathrm{Hi}$ (chunks above $g(z)$) are independent of each other and of the
      factors $y_a, y_z$ ($a, z \ne 0$ in every product; F1), so all four input combinations of every gate occur.
   8. **Completion chain** $c_k = c_{k-1} \oplus q_{k+1}$ ($m - 2$ gates; the last is an XNOR on server 2) computes $y_0$, a
      key bit of the first chunk $A_0$ of group 0 only. A flip of $c_k$ flips $y_0$, which moves the selected row of each
      table keyed by $A_0$ from $U$ to $U \triangle \{0\}$; the selected values change by $x_{p \cup \{0\}}$ (`sheet`,
      column $p$) or $\bigoplus_{v \in V} x_{\{t, 0, v\}}$ (`table`, column $t$). With the unit database $e_{\{0, a, z\}}$
      (resp. $e_{\{t, 0, v\}}$, $y_v = 1$) one selected value changes, and $y_a = 1$ makes it observable. The replacements
      need only $(c_{k-1}, q_{k+1}) \in \{0,1\}^2$, which F1 realizes alongside $y_a = 1$.

   The composed preprocessing + server circuits are also scanned mechanically by `small_case_test` (part 1,
   `scan_servers`): the whole preprocessing circuit, the stored blocks, every read (a reference mux tree $M$, a rule
   charge, exempt) and the whole answer circuit of each server form one circuit. For each gate and replacement the
   scan finds an execution (query, database) on which an answer changes, at nine configurations in both modes,
   including chunk cuts with a remainder and $h = 6$ (`sheet` block 128 with stripes of low 2 and 3; `table` block 32).

4. **Static duplicate reads.** Distinct reads address distinct tables (each table has its own blocks), so no two reads
   address the same block on every execution.
5. **Error or leakage.** None: correctness and privacy are perfect.

### Full wire comparison at all twelve listed sheet points

Here and throughout this argument tests for different substitutes may use different executions. A gate
has to agree with its substitute on **every** execution where flipping it changes an output. The following
argument handles arbitrary non-descendant wires, including primary inputs, with either polarity. The scans
above already cover the entire query circuit.

**Reconstruction.** Write D_t for the answer difference. The products E_t D_t and their nontrivial
prefix sums propagate unconditionally by single XOR paths. They correspond to distinct nonempty sets of
coordinates. On a database with just the target triple set, the three differences there are
1 XOR the two partner coordinates of y, and all other differences vanish. All three unit vectors
occur by free choice of the three coordinates, with the completion parity adjusted elsewhere. This
separates any two different sets by targeting a triple through their symmetric difference. It separates
D_t from every sum except the singleton t. A triple avoiding t with a database record through t sharing
just one target coordinate makes that remaining pair differ (set the third query bit to one).
For D_t itself the comparison must be made on targets containing t. The unit vector at t separates
it there from every other difference and every sum omitting t. Sums containing t are descendants.
A single answer input on the target-only database is zero or quadratic in the three independent bits,
whereas on a target meeting the tested set the tested expression is a nonzero affine function.
Zero data exclude complementary data wires. Varying data exclude all data-independent wires.

### Native reconstruction witnesses

Part zero of small_case_test runs reconstruction_certificate on each native (h,b)
and checks the following explicit transcript matrix through the actual reconstruction
circuit. This supplies witnesses on correlated replies, without any independence
assumption on table entries. Write t,u,v,w,z for the same letter in five successive
cyclic groups starting at t's group, and write a target by its three variables.
Only t is varied over the m coordinates. Each specified y has even parity. Hence its
last m−1 bits give legal coins and the second completed query is y XOR E.

* With target tuv, first take the zero database and zero y. Then take only record
  tuv set, with y supported first on {t,z} and next on {u,v}. The two answer pairs
  in these latter tests are (0,unit t) and (unit t,0), by the quadratic gradient.
* With target uwz, take only record tuv set and y supported on {v,z}. Then y XOR E
  has support {u,v,w}. The replies are (0,unit t), but t is outside the target.

On its own four columns difference gate D_t therefore has pattern 0111, and
product E_t D_t has pattern 0110. Both vanish outside those columns. Every nontrivial
XOR prefix has exactly the union of the 0110 patterns of the corresponding coordinates.
These patterns separate every product and partial sum from all other data wires, including
the individual replies. All such gates are unconditionally observable. Zero data exclude
complements and separate the variable data from all index-only substitutes by allowing
the database to vary at each fixed index. For D_t, use just its first three columns
where E_t is one. Every other difference, product at another coordinate or partial sum
not containing t vanishes there. The two individual replies distinguish the two ways of
making D_t one. Every sum containing t is a descendant. This proves the required
conditional comparisons as well as global distinctness.


**Preprocessing.** Every counted star is itself a stored output, with at least two distinct records.
Their intersection determines the fixed pair, then the varying letters determine the sheet and subset.
The full family of linear forms is therefore separated by the zero database and basis databases.
A singleton or constant cannot suffice. Equivalently that changed row can be selected exactly and seen
at an answer by F2. No other column or chunk uses this star gate.

**Answer data.** Denote a record by i,j,k in increasing group order. Its coefficient can enter data
wires only along the following two paths up to the indicated final products.
* Low sheet of i, column (j,k), selected coefficient y_i. It contributes y_i y_j to answer k and
  y_i y_k to answer j.
* High sheet of k, column (i,j), selected coefficient y_k. It contributes y_k y_j to answer i.

In particular, two *different* (side,chunk,column) locations can share at most one record (opposite
ends). A coefficient test uses a unit database at that record. Use zero data too to rule out complements
of data wires and vary the database to rule out query-only substitutes. All arguments prescribe only
a few chunks and external symbols simultaneously. Their groups leave a spare group for the parity,
since h is at least 16.

1. At the final products and output prefixes a change propagates unconditionally. The pair of factors
of each quadratic coefficient identifies the output coordinate given its record. A record occurs only
once in an output, with distinct products contributing disjoint nonempty sets. Different prefix sets
or individual products thus differ, including across outputs. In either earlier location, the coefficient
depends only on bits of the varying chunk, never on the other factor. Hence no earlier wire agrees.
2. For a low column (a,z) all stages through its Lo accumulation are observable on the union
y_a=1 or y_z=1. High stages through Hi and the Lo XOR Hi gate are observable on y_z=1.
Use the union for a low stage, even when Hi is empty. These conditions leave the chunk bits free.
Before the products the coefficient at an included variable u of a completed chunk is y_u.
For a packed column with r low bits, a raw leg v has high coefficients y_u and low coefficients the
fixed bits of v. The masked leg and each selection prefix have high coefficients
y_u times [low word in J], with J respectively a singleton or an initial interval of size at least two.
There is always a high variable. These distinct nonempty sets distinguish all masked wires, including
a full selection, and distinguish proper selections from raw legs. Raw legs differ by their fixed low
bits, which distinguish them also from the full selection when r is positive. When r is zero there
is only the raw read. Accumulation prefixes are distinguished by the nonempty additional chunks.
The combined Lo XOR Hi adds the other side's nonempty support. No one-term XOR is built.
3. For comparison with any other location, take a high variable u from an included chunk. Its tested
coefficient varies with y_u (fix the low word inside J if necessary). Earlier wires of the opposite
location for that record do not depend on y_u: their varying group is the opposite extreme. More
generally a prefix or combined wire with the same moving variable must be at the same pair, already
handled in step 2. For comparisons with products and output sums the possible coefficients at that
record are zero or the three displayed quadratics. Set the external factor to zero to separate a
quadratic containing y_u, keeping the other external coordinate one for a low stage. For a high stage
on y_z=1 the only such product forced to have coefficient y_u is y_u y_z at answer a, and it is a
descendant. For the combined Lo XOR Hi gate this same statement applies to both sides: use a high-side
record and y_z=1. The unused quadratic, independent of y_u, cannot agree. Raw read legs incident to
a selection need only be compared on their selected low word if treated individually. Distinct legs
then still differ by the fixed low coefficients and the full selection and every prefix using the leg
are descendants. A whole read cannot be removed: its useful bit at any one column must preserve that
column's selected contribution, and no independent remaining source supplies it. Distinct blocks are
addressed and all their positions enter the indicated selection or fold.

**Control wires.** For a decoder prefix take a column using that depth and a unit record with varying
letter u above the column's low bits. Set y_u=1 and the external factor for F2 to one. All legs
equal one there. The flip is seen for every value of the low bits, by the single continuation in
item 5. Distinct prefixes on this chunk differ, and flags in any other chunk can be held fixed while
the prefix varies. A literal or parity prefix cannot supply the nonlinear equality or its complement
on this free cube.
For a data candidate before final products we may choose the column **after** the candidate. Each
nonempty stripe has at least b² columns: each sheet length is a multiple of b², as is the block width.
Consequently choose a pair different from that of the candidate. Its contribution via the tested
location to the candidate is zero. Even if the opposite sheet supplies this record, that contribution
depends only on the opposite chunk, independent of the tested bits. For a product or output prefix
that is not a descendant, again only the opposite path can contribute. Its extra factor is a letter of
the record, never a prefix bit (u was chosen high). In these tests variation of the low bits can be
balanced in a spare group outside the chunks involved. These candidates cannot reproduce the prefix
or its complement. This choice of column also avoids any inference from a single fixed all-ones test
when comparing with a partial selector sum.

Finally, for a completion prefix take just record (0,j,k) with j and k in two later groups, and set
y_j=1. The change of y_0 is observed at answer k. Bits q_1 and q_2 are both free. The tested value
is XOR or XNOR on them with other sent bits fixed. Shorter prefixes are distinguished by varying an
additional transmitted bit, choosing j outside it. Other non-descendant controls are literals or
prefix equalities, which on the two-bit face are constant, literal or a singleton, never XOR or XNOR.
The only selected data from the group-zero chunk that can be nonzero come from letter zero.
Either y_0 is in the address, giving descendants, or the raw legs have fixed coefficient given by
their low word. Non-descendant masked legs and sums using them cannot use a flag involving y_0,
since it is the first low bit. The opposite sheet depends on the k chunk with external factor y_j.
None supplies the required parity. This proves real-size irredundancy for the sheet instances used
here without extending the assertion to unlisted table parameters.

### 6.6 Certificate files (inside this submission)
`certificates/recheck.py` (standard library; it loads this submission's `costs.py`) re-runs every scan cited above and prints one JSON
line; `certificates/results.json` holds the recorded lines. Commands, from the submission folder:
`python3 -B certificates/recheck.py query-restricted H B`, `... query-full H B`, `... flag-full H` (every rank) or
`... flag-full H R` ($R$ batches of $2^15$ ranks), `... composed-full`, and `... odc-full H B N <track checkers/odc_scan.py>`. The rewrite stages are re-checked on
every rank by `costs.py` itself (`{"mode": "verify_rewrites", "k": 9}`).

## 7. small_case_test (exhaustive) and branch coverage

`small_case_test()` (stdin `{"mode": "small_case_test", "k": 9, "part": p}`: part 0 runs items 1 to 5, part 1 runs item 6) checks:

1. **Flag circuits** (`check_flags`): at $h \in \{6, 7, 8, 16, 30, 58\}$, every rank $r \in [\binom{h}{3}]$: every group-role flag equals
   the reference colex unranking; no NOT gate; on every rank no gate is constant or equal to another wire up to negation.
2. **Whole query circuits** (`check_query`) at $(h, b) \in$ {(4,4), (5,4), (6,4), (7,4), (8,4), (4,8), (6,8), (4,16), (6,16), (4,32), (4,64), (4,128)}:
   on **every index** $i \in [n_0]$ and **every coin vector**: each $q_2$ output is one XOR of one coin with a coin-free wire and
   no other gate reads a coin, so all $2^{m-1}$ coin vectors are covered by both values of each coin, which are tested;
   $E = E(i)$ and $q_2 = Y \oplus E(i)$ exactly; the gate count equals `query_gates(h, b)`.
   The three whole-query cases at h = 4 and b = 32, 64, 128 cover the exact native letter widths, including the full count-16 half-decoder at b = 128. They execute the same Query constructor, including the penultimate full-width split where r equals h within the decoder and allow_neg is enabled. In the test the complete index range is partitioned into blocks of at most 65,536 consecutive indices with one group rank per block. The expected state is computed by direct comparisons of the three binary digits to each possible letter, after decoding that group rank by colex_triple. Every bit is compared. Across these three tests there are 4(32³ + 64³ + 128³) = 9,568,256 additional indices, each checked at both coin polarities. This is a functional check in addition to the single-wire evidence.
3. **Whole servers and preprocessing** (`check_servers`) at $h = 3$, $b = 4$, both modes, blocks 4 to 128: measured
   $S, R, B, U, G_A, G_P, C_q, C_a$ of the built circuits equal the closed forms; every stored block is readable and every
   read position non-constant in some readable block; both servers' answers equal $\nabla F$ of the completed query on
   **every query** and **every database** (the answer is linear in the database for a fixed query, and all $n_0$ unit
   databases are tested on all $2^{m-1}$ queries).
4. **Whole protocol** at $h = 4$, $b = 4$ (`table` blocks 16, 64; `sheet` blocks 32, 128): closed forms as in 3, and the
   client outputs $x_i$ for **every index** and **every coin vector** ($2^{15}$) on a seeded database, through the built
   query circuit, both built servers (reads at their computed addresses) and the built reconstruction circuit
   ($3m-1$ gates).
5. **Chunk cuts with a remainder** at $(h, b, c) = (3, 8, 3)$ (widths 3, 3, 2), `table` block 16 and `sheet` block 128:
   closed forms as in 3 and both answers equal $\nabla F$ on **every query** ($2^{23}$, in chunks of slots) for a seeded database.
6. **Composed preprocessing + server scan** (part 1, `scan_servers`, restricted set): see §6.3; every query $\times$ the
   zero, every unit and 8 seeded databases at $(h, b, c) = (3, 4, 1)$ `sheet` block 32, and 8,192 seeded (query,
   database) pairs at the other configurations of `SCAN_CASES` (including $h = 6$ in both modes); no gate and replacement
   is left without a witness. The same scan with replacement by every other existing wire (full standard) at the
   configurations of `FULL_SCAN_CASES` is the certificate `composed-full` (§6.6).

Branch coverage (the labels `small_case_test` reports; the run fails unless every label fires):

| Branch (code) | Exercised by | Used by the listed points |
|---|---|---|
| flag finalization: sweep + prune ($\binom{h}{3} \le 50{,}000$) | 1 | all |
| letter half-decoder of 2 (absorbed NOT) / of $\ge 4$ | 2 | $\ge 4$ only |
| group with one possible role / several roles | 2 | both |
| server `table` / `sheet`: stripe low = 0, 1, $\ge 2$; full stripes | 3, 4, 5 | see §5 |
| chunk cut even / with remainder (`classes`) | 3, 4 / 5 | both |
| composed preprocessing + server scan, `table` / `sheet` | 6 | both |
| flag circuit with listed rewrite stages | 1 | all |

**Run limits.** The submission declares three initial runs (part 0, part 1, `size`) and one `depir_point` check. Part 0
takes about 20 s, part 1 about 40 s and `size` under 1 s under `python3 -I -B` on a loaded
4-core machine; every run stays under 512 MB (at most about 340 MB). The
full-standard composed scans are not timed runs: they are certificates (§6.6).

## 8. Relation to published constructions

The client is the Woodruff–Yekhanin two-server scheme with a degree-3 polynomial: the servers return the gradient at
points differing in the index's weight-3 vector (D. Woodruff and S. Yekhanin, "A geometric approach to
information-theoretic private information retrieval", CCC 2005), with the database indexed by variable triples in three
distinct groups. What is new here is the concrete server side: precomputed group-aligned tables (`table`: all
rectangle parities of chunk pairs; `sheet`: one-sided star parities and a quadratic combination step), striped into
blocks so that every read is a whole block, with NOT-free one-hot selection; and an exactly counted, padding-free client
built from a combinadic unranking circuit.
