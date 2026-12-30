> **dev beta: rules and charges may change.**
> This Yukon DEV beta uses `rules.md` revision 6.4 (public beta; rules and charges may be updated with versioned notes)
> and `checker 6.3-fix9` ODC-irredundant reference circuits (`reference_circuits.py` `60b62e8f…`).

# Concrete DEPIR: exact costs of two-server private retrieval

> **Revision 6.4 (2026-12-29, DEV beta).** Key updates over revision 6.3:
> shared `(x, NOT x)` folding in reference circuits, soft 60 s warning / 900 s board-checker cap on `costs.py`,
> sticky record holders and tiny-dominance credit retention, cross-storage-budget record exemption and
> within-submission record-holder rescue (`C2-own`), the V2 dominance/margin admission rule (
> with standing `monitor.json` rule monitoring), explicit $10^{60}$ error-exponent ceiling,
> order-independent exact-MIS credit per pool, and the confirmed Yukon dev single-track per-size format (§9).

## Points that merit particular attention

Each is also marked **[review]** where it appears.

1. **Gates against reads (§4.2).** One read of a 4 KiB block costs as much as $w = 32768$ gates. This rests on an
   order-of-magnitude comparison of word-parallel CPU work with flash random reads, not a measurement.
2. **Every read node is charged (§4.2).** Reading a block a second time costs another $w$; distinct blocks are
   only recorded. This closes the lookup-table loophole; a scheme that needs a block twice reads it once and fans
   out its wires.
3. **The client's cost under conversions (§5).** Reference circuits fix the sizes exactly; the formulas that
   combine them are my derivation.
4. **No padding (§5).** A submission is rejected if a listed point contains one of five named kinds of padding:
   stored bits that no execution uses, message bits ignored or duplicated on every execution, gates or reads that
   can be removed without changing any output, static duplicate reads, and error-only subcircuits. The reviewer
   judges this, with no mechanical test, and its feedback gives the costs after removing the padding.
5. **Admission: strong dominance, 10% margin, and storage-budget records (§6.1, §5.4).** A candidate is admitted
   if it dominates a board point with more than 5% improvement on at least one cost (regardless of other nearby
   board points), OR is undominated and more than 10% better on some cost against every board point (so trivial
   $\le 5\%$ dominators are refused), OR beats a storage-budget record ($W$ within $S \le \sigma n$) by more than
   10% (exempt from margin blocking by points with $S > \sigma n$). A second pass (`C2-own`) rescues a submission's
   own-blocked record holder for each of the 15 objectives if it clears the pre-submission board. All V2, §8-B and `C2-own` admissions are tracked in `monitor.json`.
6. **Exact fixed quantities (§4).** Storage, read counts, gate counts and message lengths are claimed exactly; only
   execution-dependent quantities and error bounds may be upper bounds.
7. **Nominated direct sums (§5.3).** At most 8 per grid size per submission. The bound is a choice.
8. **Five axes with a 10% margin on any one, and no cap (§6).** On the schemes known today the boards hold 67 to 221
   points per size. A display view (§6.5) shows a short summary; the full board is the record.
9. **What is free (§3):** the binary index, independent uniform coins, wiring, constants, network input and
   output, and constructing the circuits. Objects found by exhaustive search are free to find; their use is charged.
10. **Error allowance (§7, §5).** Correctness and privacy errors of at most $2^{-128}$ (declared as integer
   exponents $128 \le k \le 10^{60}$), or exactly zero when a point claims "perfect". In a direct sum the two parts' privacy errors add, so the sum is allowed only if they total at
   most $2^{-128}$. Declared bounds are exactly the theorem's, never weaker, so that later submissions can compose
   with them.
11. **Float mode (§6).** If the platform can only compare 64-bit floats, costs are rounded up and compared exactly as
   floats; results can differ from exact mode near any comparison threshold, including the 90% margin.
12. **The needle requirement (§6.3).** The sixteen sizes are independent. A submission's points at a size stand only
   if one of them, at that size, removes a board point while being more than 5% lower on some cost, beats a record by
   more than 10% on one of 15 regime objectives, or lies far from the board: every board point is more than twice as
   high as it on some cost. At a vetoed size, only candidates that strongly dominate a point of $B_0$ ($> 5\%$ lower
   on some cost) are admitted. The objectives, the 5% and the factor 2 are choices, to be revisited with real
   submissions.
13. **Procedure-defined gate counts (§8).** A gate count may be the size of the circuit that a stated procedure
   builds. The reviewer checks that the code builds the circuit the proof describes, and that it is right on small
   cases.
14. **Whole-range theorems (§8).** An accepted theorem must hold over its whole stated range, not only at the listed
   points, because later submissions may build on it.

## 1. Problem and goal

A database $x\in\{0,1\}^n$ is held by two non-colluding servers. A client holding an index $i\in\{0,\ldots,n-1\}$
wants $x_i$, and neither server alone can tell any two indices apart beyond a tiny statistical distance. The servers preprocess $x$ once into data
structures of their choosing; a query should then touch only a small part of them.

This challenge asks for the best **exact, concrete costs** at sixteen database sizes,

$$n = 10^k \text{ bits},\qquad k = 9, 10, \ldots, 24,$$

from about 125 MB to about 125 ZB. Each size has its own leaderboard. Costs are integers, not asymptotic bounds:
a submission proves a theorem stating them for explicit parameters.

Each board is a Pareto frontier over five costs, all lower-is-better. At a glance (section 4 defines them):

| Cost | In plain words |
|---|---|
| **W**, server work | Work per query of the server that works harder: each 4 KiB block it fetches counts 32,768, each logic operation 1 |
| **S**, storage | Bits kept after preprocessing by the server that keeps more |
| **C**, communication | Bits received and sent per query by the server that exchanges more |
| **L**, client work | Logic operations the client performs per query |
| **P**, preprocessing | The higher of the two servers' preprocessing costs, each 1 per bit stored plus 1 per logic operation |

Schemes may fail or leak with tiny probability: a wrong answer with probability at most $2^{-128}$, and a
statistical distance of at most $2^{-128}$ between what a server sees for any two indices. A scheme may instead claim
perfect correctness or perfect privacy, with error exactly zero (section 7).

### Why these costs (non-normative)

The challenge targets practical cost. At these sizes a server's data structure lives mostly on flash storage,
where one scattered read costs about as much as streaming one 4 KiB block. Charging per 4 KiB block read tracks
read time to within a small factor for any access pattern, whereas counting bits can understate a scattered read
by up to 32,768×. Computation is charged so that cheap reads and messages cannot be bought with unbounded work
elsewhere. Every computation is measured the same way, by Boolean circuit size, and storage access is priced so
that the simplest schemes come out at their natural costs.

## 2. The protocol

A submission specifies a protocol
$\Pi = (\mathsf{Preprocess}_1, \mathsf{Preprocess}_2, \mathsf{Query}, \mathsf{Answer}_1, \mathsf{Answer}_2, \mathsf{Reconstruct})$:

1. **Preprocess.** For each server $j$, $\mathsf{Preprocess}_j$ maps $x$ (and its own coins) to a data structure
   $DS_j\in\{0,1\}^{S_j}$. The two structures may differ, and each is computed by its own circuit. Any state a
   server keeps, including persistent randomness, is part of its data structure. After preprocessing a server has
   no access to $x$ except through its own $DS_j$.
2. **Query.** On $i$ and fresh client coins, output client state and one query $q_j$ for each server. Queries may
   not depend on $x$.
3. **Answer.** Server $j$ receives only $q_j$ (and its own coins), reads blocks of $DS_j$, possibly adaptively, and
   sends one answer $a_j$. There is one message each way per server and no communication between servers. Every
   message is a bit string of a fixed, public length: $C_{q,j}$ bits for $q_j$ and $C_{a,j}$ bits for $a_j$.
4. **Reconstruct.** From its state and $(a_1,a_2)$, the client outputs a bit.

**No client hints.** Before a query the client holds only $n$, the public description of the scheme and fresh
coins: no string that depends on $x$, no output of preprocessing, and no state from earlier queries. Offline/online
PIR, schemes with a database-dependent hint (however small), and schemes whose costs hold only amortized over many
queries are outside this challenge.

## 3. Computation model

Every algorithm in section 2 is a **Boolean circuit**, fixed for the parameters of the point being claimed.

- A **gate** is any function with at most two input bits and one output bit. Each gate costs 1. Wires, fan-out and
  constants are free.
- **Inputs are bits in fixed formats.** The index $i$ is given as $\ell = \lceil\log_2 n\rceil$ wires holding its
  unsigned binary value ($\ell = 0$ when $n = 1$); any other encoding of $i$ is computed by charged gates. Coins are
  independent uniform bits, a fixed number per circuit, independent across circuits and of everything else. Any
  other distribution, and any correlation beyond wiring the same coin to several places, must be derived from coins
  by the circuits, with their gates charged as usual. (Such distributions can be sampled approximately, within the
  error allowance of section 7.) Queries and answers are wire vectors of their
  fixed lengths.
- **Free inputs and outputs.** Receiving or producing these costs nothing: the database, as the input of
  preprocessing only; the index; coins; queries and answers, whose length is charged in $C$; and the output bit.
- **Reads.** An answer circuit may contain **read nodes**. A read node takes a block address and outputs the $w$
  bits of that block of $DS_j$, where block $t$ is bit positions $[t\cdot w, (t+1)\cdot w)$ and $w = 32768$
  (4 KiB).
  - The address is a computed offset plus a hard-wired integer constant base, which may be negative. The offset is
    a vector of wires holding an unsigned binary number in a fixed order of significance, with no implicit decoding.
    Adding the constant base is the only free operation on it, and it does not wrap **[review]**.
  - Every address must lie in $[0, \lceil S_j/w\rceil)$ on every execution. Positions at or beyond $S_j$ in the
    last block read as constant zeros; they are not stored.
  - Stored values enter the answer circuit only through the outputs of read nodes, including reads at constant
    addresses; no other wire carries a bit of $DS_j$.
  - Reads may be adaptive: an address may depend on earlier reads. **Every read node in the fixed circuit is
    evaluated on every execution**, including when its output is later discarded; adaptivity changes addresses, not
    the set of read nodes.
- **Storing** the data structure costs 1 per bit written.
- The circuits must be produced by a stated deterministic procedure. Running that procedure is not charged. So a
  public object such as a design or a matching-vector family may be found by exhaustive search, as long as the proof
  shows one exists; every gate that uses it is charged **[review]**.
- A gate count may be stated as the number of gates of the circuit that such a procedure builds, instead of as a
  closed form (a **procedure-defined count**, §8). The count is still exact. Simplifications the procedure applies,
  such as folding constants or merging identical gates, are part of the circuit it describes.

## 4. Costs

Each cost below is given first in plain words and then formally. **Where the two could be read differently, the
formal definition governs.**

**For every cost.** It is the worst case over every database, every index and every value of the coins, failure
cases included. It is worked out for each server separately, and the board records the costlier server. All costs
are proved for the same protocol and parameters, and the board uses the claimed values.

**Exact and bounded quantities [review].** $S_j$, $R_j$, $G_{A,j}$, $G_{P,j}$, $C_{q,j}$, $C_{a,j}$, $G_Q$ and $G_R$
are fixed numbers for a fixed circuit, and are claimed exactly. $B_j$ and $U_j$ depend on the execution and may be
claimed as exact worst-case values or proven upper bounds, with $B_j \le R_j$ and $U_j \le S_j$; the error bounds of
§7 are proven bounds. A claimed value is never looser than the submission's own theorem gives. An exact gate count
may be procedure-defined (§3, §8).

### 4.1 Per-server quantities

For server $j$:

| Quantity | In plain words | Formally |
|---|---|---|
| $S_j$ | Bits the server keeps after preprocessing | Length of $DS_j$ |
| $R_j$ | Times the server fetches a block to answer a query | Number of read nodes in the answer circuit |
| $G_{A,j}$ | Logic operations the server performs to answer | Gates of the answer circuit |
| $G_{P,j}$ | Logic operations to build the server's structure | Gates of the preprocessing circuit |
| $C_{q,j}$, $C_{a,j}$ | Bits the server receives, and bits it sends back | Lengths of $q_j$ and $a_j$ |
| $B_j$ (recorded) | Different blocks the server fetches | Distinct blocks of $DS_j$ addressed by read nodes, worst case |
| $U_j$ (recorded) | Different stored bits the server actually uses | Distinct positions below $S_j$, excluding alignment gaps (§5), among read-node output wires that feed a gate, a read address or an output, worst case |

The client has $G_Q$, the logic operations to make its queries (gates of the query circuit), and $G_R$, those to
decode the answers (gates of the reconstruction circuit).

**Layout.** The scheme chooses where each bit of $DS_j$ sits, and the block counts depend on it, so the proof must
state the layout. Without a layout argument, $B_j \le \min(R_j, \lceil S_j/w\rceil)$ always holds. Useful facts: an
aligned $w$-bit record lies in one block, and a contiguous run of $L$ bits touches at most $\lceil L/w\rceil + 1$
blocks.

### 4.2 The five scored costs

**W, server work.** The work done to answer one query by the server that works harder. Each block it fetches from its stored
structure costs 32,768 units, whatever share of the block it uses, and fetching the same block again costs again
**[review]**. Each logic operation costs 1, so one block fetch weighs as much as 32,768 operations **[review]**.

$$W = \max_j\,(w\cdot R_j + G_{A,j}).$$

**S, storage.** The bits kept after preprocessing by the server that keeps more.

$$S = \max_j S_j.$$

**C, communication.** The bits received and sent for one query, its query plus its answer, by the server that
exchanges more.

$$C = \max_j\,(C_{q,j} + C_{a,j}).$$

**L, client work.** The logic operations the client performs to make its queries and decode the answers.

$$L = G_Q + G_R.$$

**P, preprocessing.** The higher of the two servers' preprocessing costs. A server's preprocessing cost is 1 for
each bit it stores plus 1 for each logic operation used to build its structure.

$$P = \max_j\,(S_j + G_{P,j}).$$

$B = \max_j B_j$, $U = \max_j U_j$ and the per-server quantities are recorded on every point.

**Examples.** A server that fetches $R$ blocks named by its query and forwards them, with no logic operations,
costs $w\cdot R$; one more operation costs $w\cdot R + 1$. A server that stores the database as it is, with no
preprocessing operations, costs $P_j = n$. The board takes the larger server in each case. For $n \ge 2$, a client
cannot read its bit straight off an answer: with no gates its output would be a fixed answer wire, whose
distribution is almost the same for every index (§7), so it could not equal $x_i$ for a database holding both
bit values. In the full-download scheme, for instance, the client selects bit $i$ with a multiplexer tree of
$3(n-1)$ gates.

### 4.3 Limits

A candidate at grid size $n$ (§5) must satisfy

$$\lceil n/2\rceil \le S \le \max(1000\,n,\ 10^{14}).$$

The lower limit is the information-theoretic floor when the two servers may store different structures
($S_1 + S_2 \ge n$). The upper limit keeps storage within a practical bound; it does not by itself exclude
tabulating answers. Native points are building blocks and are not themselves held to these storage limits.

Every number a submission declares (each native point's per-server quantities, $G_Q$, $G_R$, nominations) must be at
most $10^{60}$; a declared number above it makes the submission invalid, as a whole. Every scored cost and
per-server quantity of a candidate must also be at most $10^{60}$; a candidate with a larger one is dropped. The cap
does not apply to the products of §6.2, which are computed exactly. Error bounds are kept as integer exponents $k$
(meaning $2^{-k}$), with $128 \le k \le 10^{60}$ (§7), so $2^{-10^{60}}$ is representable while every declared
integer stays bounded at $10^{60}$.

## 5. Native points and conversions

A submission states its costs as **native points**: a database size $n_0$ (any positive integer) with proved values
of every quantity in §4.1 for each server, $G_Q$, $G_R$, and the error bounds $\varepsilon_c$ and $\varepsilon_p$ of §7. The board derives **candidates** at each grid size $n$
from native points by the conversions below, which hold for every scheme in this model; a submission need not prove
them. Conversions apply to native points only, never to other conversions, and every candidate is finally padded
to $n$ (§5.1). A composition that a submission proves as its own native point is a native point like any other; the
limits on nominations in §5.3 apply only to the automatic conversions.

**No padding [review].** Each native point is a distinct scheme, with one claimed value per quantity (§4). A point is
rejected if it contains **padding** of any of these kinds (this is unrelated to padding the database to a larger
size, §5.1, which is a conversion and is allowed):

1. stored bits that no execution **uses**: on every execution, the bit is either not read or, if its block is read,
   its wire feeds no gate, read address or output (the test that defines $U_j$, §4.1). Examples: headers, metadata,
   unused copies, and junk written into the unused tail of a block that is always read. Alignment gaps of copies
   (below) are not padding, nor are unused positions that the proof shows keep later records within their blocks;
2. query or answer bits that the recipient ignores on every execution, and **duplicate message bits**: a query or
   answer bit that equals another bit of the same message on every execution;
3. gates or reads that can be removed without changing any output on any execution, where removing one means
   connecting each of its consumers instead to a constant or to another existing wire, possibly negated. Only single
   gates and reads are compared with existing wires: this does not ask for minimal circuits. This output-level
   standard is enforced jointly by the reviewer and the protected checker as follows:
   - **Reviewer enforcement:** the reviewer rejects dead gates (feeding no output on any execution); standalone NOT
     gates whose negation can be absorbed into their consuming two-input gate(s); any gate whose own output wire
     evaluates identically to a constant (`0` or `1`) or to another existing non-descendant wire (or its negation,
     **except** a NOT gate whose output directly feeds a read address or a circuit output, where negation cannot be
     absorbed into a consuming two-input gate) on every valid execution (for example, a multiplexer that picks one
     of two copies of the same bit with a coin always equals the first copy, or a live tautology `v_0 ∨ ¬v_0 ≡ 1`);
     **any gate or subcircuit whose contribution to every output cancels or is masked off identically on every
     execution by a local algebraic identity** (for example, XOR-ing a dummy wire `d` into two branches that are
     later XOR-ed together, `(a ⊕ d) ⊕ (b ⊕ d) = a ⊕ b`, or masking a dummy wire `d` under a disjoint guard,
     `x ∧ (y ⊕ (¬x ∧ d)) = x ∧ y`) while playing no role in establishing correctness, privacy, or any stated
     structural invariant of the proof; and removable reads whose output wires feed no gate, read address, or
     output. The reviewer is not required to run a global observability don't-care (ODC) search, and incidental
     multi-step arithmetic ODCs inside subcircuits that establish a stated proof invariant are checked mechanically
     by the checker scan below rather than by manual reviewer search.
   - **Checker enforcement (shipped scanner):** the protected checker (`checkers/depir_point.py` using
     `checkers/odc_scan.py`, both shipped in the challenge package so submitters can run the exact same scan
     locally before uploading) runs an exact single-gate output-level ODC scan at the submission's small-case
     parameters (inside the 120 s Yukon sandbox for circuits up to `50,000` `(valid_index, active_coin)` vectors;
     larger analytic boundary parameters are verified by the lab's board checker outside the sandbox). For every
     reachable counted gate, the scan tests replacement by `{0, 1, a, ¬a, b, ¬b}` (plus any absorbable standalone
     NOT gate feeding a two-input gate, preserving the exemption for NOT gates feeding only a read address or
     circuit output) and compares **all** circuit outputs (both queries' wires, answer outputs, and reconstruction
     output) across **all** valid executions **including all coin assignments `z`**. Any finding rejects the
     submission and emits structured feedback listing each removable gate, its replacement, and the repaired
     `(W, S, C, L, P)` costs.
   - **Reference-circuit exemption:** the challenge's own reference circuits (`D`, `E`, and `M` in
     `checker/reference_circuits.py`) are fixed rule charges under §4 and are **exempt** from the submission §5
     kind-3 scan; the lab prunes them itself (`checker 6.3-fix9`) to be output-level irredundant;
4. **static duplicate reads**: a read node that, on every execution, addresses the same block as another read node,
   so that its wires could be replaced by that node's. Two adaptive reads that coincide only on some executions are
   not padding;
5. subcircuits whose only effect is to add error or leakage.

Padding can only make a point worse, so the rule protects the honesty of each point's numbers rather than the
board's records: without it, deliberately worsened copies of one scheme could sit on a board as false trade-offs
until someone submits the clean scheme. A padded point makes the reviewer reject the submission (the verdict is on
the whole submission, §8). The feedback names the padding and gives the costs after one stated repair: removing the
named padding and nothing else (for a static duplicate read, rewiring it to the first read node). Where the proof
does not make that repair's costs derivable, the feedback says so. The feedback is advice; a resubmission is reviewed
afresh. The rule applies to each submission on its own, so it holds across submissions as well as within one. It
concerns the points a submission lists, and later instantiations of its theorem, not the theorem's truth: a theorem
whose stated range contains padded instances can be true, but those instances cannot be listed, by it or by a
submission that cites it.

**Placement.** Every copy of a structure starts at a block boundary. On each server, every copy except the last
occupies $\bar S_{X,j} = w\lceil S_{X,j}/w\rceil$ bits, with its alignment gap stored as written zeros; the last copy
occupies $S_{X,j}$ bits. Reads in copy $t$ use a constant base, which is free (§3). Positions in alignment gaps are
stored and count in $S_j$ and $P$, but not in $U_j$.

**Reference circuits [review].** Client overheads are charged at the exact size of the circuits built by
`checker/reference_circuits.py` (`checker 6.3-fix9`, SHA-256 `60b62e8f…`): its shared `Circuit.gate` builder folds
constant inputs, single-argument tables, $f(x, x)$, and $f(x, \neg x)$, and merges identical gates, and all three
reference constructions (`D`, `E`, `M`) are verified output-level `{0, 1, a, ¬a, b, ¬b}` ODC-irredundant over their
full $\ell$-bit domains $[0, 2^\ell)$ (where $\ell = \max(1, (n - 1).\text{bit\_length()}) = \lceil\log_2 n\rceil$).
Because `D` can still have restricted-range ODCs on $[0, n)$ when $n < 2^\ell$, `D`, `E`, and `M` remain explicitly
exempt from the submission §5 kind-3 scan. Exact closed forms:
- $D(n, m)$ (`divmod_constant`, range-aware carry-delta restoring divider): for every $\ell$-bit input $v$, output
  $\lfloor v/m\rfloor$ and $v \bmod m$. Write $k = v_2(m)$, $m_{\mathrm{odd}} = m / 2^k$, $\ell' = \ell - k$, and
  $d = (m_{\mathrm{odd}} - 1).\text{bit\_length()}$. If $m_{\mathrm{odd}} = 1$ (power of two) or $\ell' < d$, then
  $D(n, m) = 0$. Otherwise, with $s = \ell' - d + 1 \ge 1$, $w_{\mathrm{diff}} = (2^d - 1 - m_{\mathrm{odd}}).\text{bit\_length()}$,
  and $\sigma = \mathbf{1}[3 m_{\mathrm{odd}} \le 2^{d+1}]$,
  $$D(n, m) = \big(2d - 1 + \max(0, w_{\mathrm{diff}} - 1)\big) + (s - 1)(3d - 1) - \max(0, s - 2)\,\sigma.$$
  (Representative counts: $D(10^9, 3) = 143$, $D(10^9, 5) = 196$, $D(10^9, 999{,}999) = 644$, $D(10^{24}, 3) = 393$,
  $D(10^{24}, 52{,}860{,}229{,}080) = 4{,}407$.) Outputs are zero-extended or truncated to needed widths by wiring.
- $E(n, m)$ (`add_constant`): for every $\ell$-bit input $v$, output $(v - m) \bmod 2^\ell$ and $[v \ge m]$. If
  $m \equiv 0 \pmod{2^\ell}$ then $E(n, m) = 0$; otherwise with $k_0 = v_2(m) < \ell$,
  $E(n, m) = 2(\ell - k_0) - 1$ if $0 < m < 2^\ell$ and $\max(1,\; 2(\ell - k_0) - 2)$ if $m > 2^\ell$.
- $M(k, b)$ (`build_mux_tree`): select one of $k$ strings of $b$ bits by a binary index, a tree of $k - 1$ two-way
  multiplexers per bit: $M(k, b) = 3(k - 1)\,b$ gates. On an index $\ge k$ its output is unspecified.

For $k$ copies of a point $X$, the client either selects the right sub-answer from each server and decodes once, or
decodes every copy and selects one bit, whichever costs fewer gates:

$$\mathrm{Sel}(X, k) = \min\Big(G_{R,X} + M(k, C_{a,X,1}) + M(k, C_{a,X,2}),\ \ k\,G_{R,X} + M(k, 1)\Big).$$

### 5.1 Padding

A native point $X$ with $n_X \ge n$ serves size $n$ with the same per-server values. The index is zero-extended and
the database padded with zeros, both free; the claimed costs and error bounds remain valid.

### 5.2 Copies sharing one query

If $n_X < n$, then $k = \lceil n/n_X\rceil$ copies of $X$ serve $n$. The database is split into $k$ parts of $n_X$
bits, the last padded. The client computes the part $t$ and offset $o$ of $i$ with $D(n, n_X)$, sends one query for
$o$, and each server answers on every copy. The client recovers the $t$-th copy's bit by the cheaper strategy in
$\mathrm{Sel}$. Per server $j$:

| Quantity | Value |
|---|---|
| $S_j$ | $(k-1)\,\bar S_{X,j} + S_{X,j}$ |
| $R_j$, $B_j$, $U_j$, $G_{A,j}$, $G_{P,j}$ | $k$ times the native value |
| $C_{q,j}$, $C_{a,j}$ | $C_{q,X,j}$, $k\,C_{a,X,j}$ |
| Error bounds $\varepsilon_c$, $\varepsilon_p$ | $X$'s, unchanged: one query is sent and one copy determines the output |

and $L = G_{Q,X} + D(n, n_X) + \mathrm{Sel}(X, k)$.

### 5.3 Nominated direct sums

A submission may nominate, for each grid size, **at most 8** automatic direct sums $(X, a, Y, b)$ of its native points ($X$ and $Y$ may be the same point),
with $a, b \ge 1$ and $a\,n_X + b\,n_Y \ge n$ **[review]**. Indices below $a\,n_X$ go to the $X$ part, the rest to the
$Y$ part. The client feeds $i$ to $D(n, n_X)$ and $E(n, a\,n_X)$, and the difference from $E$ to $D(n, n_Y)$.
The remainders are always valid offsets, so the part that does not hold $i$ receives a valid dummy query. The client
queries both parts with **independent coins**, so for each server the pair of queries is a product of two
independent queries, each within its part's privacy error of the same distribution for every index. It recovers a
bit from each part and selects one with the flag from $E$. Per server $j$, with $X$'s copies placed before $Y$'s:

| Quantity | Value |
|---|---|
| $S_j$ | $a\,\bar S_{X,j} + (b-1)\,\bar S_{Y,j} + S_{Y,j}$ |
| $R_j$, $B_j$, $U_j$, $G_{A,j}$, $G_{P,j}$ | $a$ times $X$'s value plus $b$ times $Y$'s |
| $C_{q,j}$, $C_{a,j}$ | $C_{q,X,j} + C_{q,Y,j}$, $a\,C_{a,X,j} + b\,C_{a,Y,j}$ |
| Correctness error $\varepsilon_c$ | $\max(\varepsilon_{c,X}, \varepsilon_{c,Y})$: only the part holding $i$ decides the output |
| Privacy error $\varepsilon_p$ | $\varepsilon_{p,X} + \varepsilon_{p,Y}$: the server sees both parts' queries |

A nominated direct sum is valid only if $\varepsilon_{p,X} + \varepsilon_{p,Y} \le 2^{-128}$, where a perfect bound
counts as 0: for example a perfect part with any valid part, or two parts each with $k \ge 129$ **[review]**.

The cost $L$ is

$$L = G_{Q,X} + G_{Q,Y} + D(n, n_X) + E(n, a\,n_X) + D(n, n_Y) + \mathrm{Sel}(X, a) + \mathrm{Sel}(Y, b) + 3,$$

with $\mathrm{Sel}(X, 1) = G_{R,X}$.

The final 3 gates select between the two reconstructed bits.

### 5.4 A submission's candidates

At each grid size the candidates are every native point that pads to $n$, the copies of every native point with
$n_X < n$, and the nominated direct sums. Candidates violating §4.3, or whose error bounds exceed §7's, are dropped, and of the rest only those not
dominated by another candidate on $(W, S, C, L, P)$ are kept. Let $B_0$ be the board at size $n$ before the submission. The filtered candidates go to the board in two passes:

1. **Sequential pass.** One at a time in increasing lexicographic order of $(W, S, C, L, P)$, each candidate is tested
   under §6.1 against the live board as it stands, including candidates of the same submission admitted before it.
   Identical cost vectors keep the first in the submission's own order.
2. **Own-blocked record rescue (`C2-own`).** For each of the 15 regime objectives in §6.2 table order, take the
   submission's best feasible filtered candidate $c^*$ (breaking ties by lexicographic $(W, S, C, L, P)$). If $c^*$ is
   not already on the live board, strictly improves on the live board's minimum value for that objective (or the live
   board has no feasible point), and would be admitted under §6.1 against $B_0$ alone, admit $c^*$ (removing any live
   board points it dominates). This admits at most 15 rescued points per submission and preserves the antichain
   invariant, because a strict minimizer of a monotone objective cannot be dominated by any live board point.

All steps in this section use the exact integers. Once a grid size has been processed, the needle requirement (§6.3)
decides whether the submission's admissions at that size stand.

## 6. Boards and admission

There are sixteen boards, one per grid size. Each is a Pareto frontier over $(W, S, C, L, P)$, lower is better.
A board has no limit on its number of points.

### 6.1 Admission

**Admission rule [review].** In plain words: a candidate gets on the board if it beats some board point on every cost and by more than 5% on at
least one cost, OR if no board point dominates it and it is more than 10% better on some cost against every board
point, OR if it beats a storage-budget record ($W$ within $S \le \sigma n$) by more than 10%.

Formally: a candidate $c$ **dominates** a board point $Q$ if $c_X \le Q_X$ for all five costs
$X \in \{W, S, C, L, P\}$ and $c_X < Q_X$ for at least one; it **strongly dominates** $Q$ if it dominates $Q$ and
$20\cdot c_X < 19\cdot Q_X$ for at least one cost $X$. Against a board $B$, $c$ is admitted if and only if at least
one of the following three conditions holds:

1. **Strong dominance:** $c$ strongly dominates at least one point $Q \in B$.
2. **Margin clearance:** no point of $B$ dominates $c$, and for **every** point $Q \in B$ (including any point that
   $c$ dominates by at most 5%) there is a cost $X \in \{W, S, C, L, P\}$ with $10\cdot c_X < 9\cdot Q_X$.
3. **Storage-budget record beater:** for some storage budget $\sigma \in \{1, 1.1, 2, 4, 16, 64\}$, $c$ satisfies
   $S_c \le \sigma n$ (for $\sigma = 1.1$: $10\,S_c \le 11\,n$) and beats $B$'s live $W$-within-$\sigma n$ minimum by
   more than 10% ($10\cdot W_c < 9\cdot r$, or $B$ has no feasible point). Against points $Q \in B$ with
   $S_Q \le \sigma n$ this implies $10\cdot W_c < 9\cdot W_Q$ automatically, and points with $S_Q > \sigma n$ cannot
   dominate $c$, so exempting $c$ from the margin against points outside $\sigma n$ preserves the antichain invariant.

Candidates are considered one at a time (§5.4); each admitted point removes every board point it dominates. A
candidate with exactly the cost vector of a board point does not dominate it, and is not admitted. Trivial dominators
($\le 5\%$ gain on every cost) are refused unless they clear clause 2 or clause 3. Clause 1 always evicts at least one
board point, so it never increases the board's size; it can leave two board points within factor $10/9$, which sticky
records (§6.2) and independent-set credit (§6.4) prevent from inflating credit.

**Standing rule monitoring (`monitor.json`).** V2 admission (§6.1) and storage-budget record rescue (§6.1 clause 3 and §5.4
`C2-own`) are adopted under a standing monitoring condition: every board run writes a `monitor.json` summary block
recording total board points, board growth, close pairs within $10/9$, superseded replacements, close-pair
double-holds of credit or a record, any record worse than plain §6.1, and every §8-B and `C2-own` event, tracked
against the v2-final baseline (4,995 points, 97 close pairs, 63 superseded replacements, 0 double-holds). Any
close-pair double-hold or record worse than plain §6.1 is flagged immediately for organizer review. The margin is measured on $S$ itself:
with the floor at $n/2$, storage near $n$ is not a special regime.

**Exact comparison.** Admission, dominance and eviction use the exact integers. If the platform can only compare
64-bit floats, each cost is first rounded up to the nearest float, and the margin, dominance and equality tests of
this section are then applied exactly to those rounded values; costs that round to the same float are equal
**[review]**. Results can then differ from exact mode whenever a comparison is within float precision of its
threshold, including the 90% margin, and later admissions can differ in turn. The exact
integers are kept with every point.

### 6.2 Regime records and coverage

These definitions serve the needle requirement (§6.3), credit (§6.4) and the display view (§6.5). They do not change
admission.

**Regime objectives.** At grid size $n$, each of these 15 objectives gives a value, lower is better, to the points
feasible for it:

| Objective | Value | Feasible points |
|---|---|---|
| $W$ within storage $\sigma n$, for $\sigma = 1, 1.1, 2, 4, 16, 64$ | $W$ | $S \le \sigma n$ (for $\sigma = 1.1$: $10\,S \le 11\,n$) |
| $W$ | $W$ | all (storage is capped by §4.3) |
| $C$, $L$, $P$, $S$ | that cost | all |
| $W\cdot L$, $W\cdot C$, $C\cdot L$, $W\cdot P$ | the product | all |

The storage budgets span the regimes of the literature, from storage near the database size up to the cap. The
feasibility test $S \le \sigma n$ always uses exact integers. In float mode (§6.1), the values and the record test
use the rounded costs and compare them as §6.1 does.
Aggregates are products, not sums: a product's minimizer does not change when one cost is rescaled, so it needs no
exchange rate between costs beyond the one already in $W$.

**Records.** A board's **minimum** for an objective is the least value among its feasible points; a board with no
feasible point has no record. A point **beats a value $r$** if it is feasible and either there is no existing record
or $10\cdot v < 9\cdot r$, where $v$ is the point's value.

**Sticky record holders (for credit and display).** When an objective first gains a feasible point, the earliest
admitted point achieving the minimum becomes its **record holder**. Thereafter, while that record holder remains on
the board, it keeps the record until a later admitted feasible point beats its value by more than 10%
($10\cdot v < 9\cdot r_{\text{holder}}$). If the current record holder is evicted by dominance, the record passes to
the earliest admitted feasible point on the resulting board with the least value (subject to the tiny-dominance
credit rule of §6.4). Needle tests (§6.3) and storage-budget admission (§6.1 clause 3) compare against the board's
minimum value $r$, while §6.4 credit and §6.5 display use the sticky record holder.

**Coverage.** A point $q$ **covers** a point $p$ **within factor $t$** if $q_X \le t\cdot p_X$ for every cost
$X \in \{W, S, C, L, P\}$: $q$ is nowhere more than $t$ times as high as $p$. The **coverage distance** of $p$ from a
set of points $B$ is the least such factor over $B$,

$$d(p, B) = \min_{q\in B}\ \max_{X} \frac{q_X}{p_X},$$

and is infinite when $B$ is empty. Tests against a factor compare cross-multiplied integers, so no division is needed.
For example, $d(p, B) \le 1$ means a board point is at most as high as $p$ on every cost. The admission margin of
§6.1 is the same notion with $t = 10/9$: a candidate is admitted only if no board point that it does not dominate
covers it within $10/9$.

**What the board keeps (non-normative).** Every candidate that the margin rejects has a board point covering it
within $10/9$, and every evicted point is dominated by its evictor, so for every candidate of every accepted
submission the board keeps a point covering it within $10/9$. Hence its records for $W$, $C$, $L$, $P$ and $S$ are
within $10/9$, and for the four products within $100/81$, of the best candidate of any accepted submission at that
size. Candidates of a vetoed submission (§6.3) are not covered: a point it provisionally admitted may have blocked
another of its own points, and both go. With §6.1 clause 3, the same $10/9$ guarantee now holds inside each storage budget $\sigma n$ directly: no point
outside $\sigma n$ can block a candidate that improves $W$ within $S \le \sigma n$ by more than 10%. Note that
§6.1 clause 1 (strong dominance) can place an admitted point within $10/9$ of an unrelated board point, without
growing the board or breaking the antichain invariant.

### 6.3 The needle requirement [review]

The sixteen grid sizes are independent: at each size, a submission must move the needle for its points there to
stand. At grid size $n$ it moves the needle if at least one of its candidates admitted under §6.1 does one of the
following, measured against $B_0$, the board at that size as it stood before the submission:

1. it **dominates** a point of $B_0$, and so removes it, and is more than 5% lower than that point on at least one
   cost ($20\cdot\text{new} < 19\cdot\text{old}$);
2. it **beats the record** of $B_0$ for one of the 15 regime objectives (§6.2);
3. it **lies far from $B_0$**: no point of $B_0$ covers it within factor $\gamma = 2$, that is, every point of $B_0$
   is more than twice as high as it on at least one cost.

At a size where it does not, none of its candidates there is admitted except those that **strongly dominate** a
point of $B_0$ ($> 5\%$ lower on at least one cost). These are admitted on their own by the procedure of §6.1 applied
to them alone, so genuine cleanups replace their incumbents while trivial $\le 5\%$ dominators are not admitted. At a size where it does, all its admissions there stand,
including points that do none of the three. The test uses only the declared numbers and is applied by the board
checker, in the same comparison mode as §6.1. On an empty board every feasible point beats every record, so the
first submission at a size passes there. The rule is the same whether stage 2 makes each grid size a separate
submission or not. The reviewer's verdict is still on the whole submission (§8), because one theorem covers all its
sizes.

*Why (non-normative).* Uncapped admission lets a submission list points that only fill in between existing ones
(curve-filling), or many differently worsened variants of a scheme it does not submit. Each such point can pass the
margin, but points made only of them add nothing at their size. The requirement asks for a real advance at that
size: an advance at another size does not carry them, and neither does a trivial improvement at their own (hence the
5% in clause 1). Clause 3 is a backstop for new kinds of trade-off that the 15 objectives do not name. It compares
each point with $B_0$, not with the submission's other points, so two near-identical points far from $B_0$ both pass;
credit (§6.4) counts them once. The factor $\gamma = 2$ is larger than the margin's $10/9$, and it will be revisited
with real submissions. In a replay of the six scheme families known today, submitted one family at a time, revision
6.2's whole-submission test passed every family in all 720 orders on dominance and records alone; with independent
sizes and the 5% bar, the boards of 18 orders tested (the default, its reverse and 16 random ones) are identical to
those without the requirement.

### 6.4 Credit

Recognition follows contribution, not the number of points on a board. At each size, compute the chosen set by
running the display selection (§6.5) to completion without its 32-point limit: first the sticky record holders
(§6.2), then repeatedly the board point farthest by coverage distance from the points already chosen, until every
board point is covered within factor 2. Ties in the coverage fill are broken canonically by lexicographic
$(W, S, C, L, P, \text{pools})$ rather than by admission order, so the chosen set on any fixed board and record-holder
assignment does not depend on submission ordering.

**Order-independent credit per pool (exact MIS).** For each pool $p$, restrict the chosen set to the points whose
pool list contains $p$, giving each point weight $1/|\text{pools}(c)|$ ($1$ for a single-pool point, $1/2$ for a
direct sum combining two distinct pools). Form the conflict graph on those chosen points of pool $p$ where an edge
joins two points if either covers the other within the admission margin ($10/9$). Pool $p$'s credit at that size is
the exact **maximum weight of an independent set** in this graph (computed per connected component). Because
factor-2 thinning keeps components tiny (at most 5–8 vertices on today's boards), the exact maximum is fast,
strictly order-independent on any fixed board, monotone when chosen points are added, and prevents splitting a
theorem's points across submissions from earning extra credit.

**Pools and tiny-dominance retention.** A pool is an accepted theorem. Points that a submission lists as instances of
a theorem it cites, at new parameters, belong to that theorem's pool, with their submitter named. A conversion (§5.1
to §5.3) belongs to the pools of its native points, and a direct sum of points from two distinct pools gives half a
unit to each (implemented directly in the board checker). If a point ever evicts an incumbent that it dominates by at
most 5% on every cost (for example via a rescue path), the evicted point's credit pool is retained on the replacement
point so a trivial dominance gain cannot transfer credit from the original scheme.

**Building on accepted results.** Anyone may build on a theorem accepted in an earlier submission, with attribution:
cite it among the submission's prior results, use it as proved over its stated range (§8), and prove what is new. A
new construction or composition built this way is the new submission's own theorem.

### 6.5 Display view (non-normative)

The full board is the scored record. A size's page may also show a short view: first the sticky record holder (§6.2) for each of
the 15 objectives (a point holding several records is shown once), then a coverage fill, which repeatedly adds the
board point farthest, by coverage distance, from the points already shown, until every board point is covered
within factor 2 by some shown point, or the view holds 32 points. Ties in the coverage fill are broken
lexicographically by $(W, S, C, L, P, \text{pools})$. Credit
(§6.4) uses the same selection, run to completion. The page states the factor the view achieves. The full board is
one click away. On the boards of the schemes known today, the records take 7 to 11 points, and 32 points cover every
board point within factor 2 up to $n = 10^{13}$ and within 3.75 at every size. This view is a presentation choice and
will be revisited once the challenge runs on Yukon's development site.

## 7. Correctness and privacy

A scheme may err or leak a little, within tiny bounds. Each native point states two **error bounds**, a
correctness bound
$\varepsilon_c$ and a privacy bound $\varepsilon_p$, and proves both below. Each is declared either as **perfect**,
meaning $\varepsilon = 0$ (the error is exactly zero), or as an integer $k$ with $128 \le k \le 10^{60}$, meaning $\varepsilon = 2^{-k}$.
Every candidate at a grid size must have $\varepsilon_c \le 2^{-128}$ and $\varepsilon_p \le 2^{-128}$; section 5 says
how conversions change them. Claiming perfect is recorded with the point but not scored.

**Declared bounds are the theorem's [review].** A point declares exactly the bounds its theorem states, rounded only
to this form: perfect if the theorem's error is zero, and otherwise the largest integer $k$ with the theorem's bound
at most $2^{-k}$. A weaker declaration, such as $2^{-128}$ for an error the theorem's own proof shows is zero, is
not allowed, because later submissions compose with declared bounds: in a direct sum the privacy errors add (§5.3).
The theorem states, as an exact expression, the strongest bound its own proof establishes, and the declaration is
that bound's encoding in this form; the reviewer compares the encodings. It does not ask whether a different proof
could do better: a proof that bounds an error by $2^{-128}$ gives $k = 128$, even if the scheme is in fact perfect.

**Correctness.** In plain words: whatever the database and the index, the client gets the right bit except with
probability at most $\varepsilon_c$. Formally: for every $x\in\{0,1\}^n$ and every $i$, the probability over all coins
(the client's, the servers' and preprocessing's) that the client outputs a bit other than $x_i$ is at most $\varepsilon_c$.
Correctness only for random databases, or only on average over indices, does not qualify.

**Privacy.** In plain words: whatever the database, what one server sees for one index is statistically almost
indistinguishable from what it sees for any other index. Formally: for each server $j$, every $x$ and every
$i, i'$, the statistical distance between the server's complete views for $i$ and for $i'$ is at most $\varepsilon_p$.
The view is the server's data structure, its coins, the query it receives, the blocks it reads and the answer it
sends. Its structure and coins do not depend on the index, and the rest is computed from them and the query, so this
distance equals the statistical distance between the server's query distributions for $i$ and $i'$. Two colluding
servers are not protected against, and the database need not be hidden from the servers.

Statistical distance is half the sum, over all possible values, of the absolute difference of the two
probabilities.

## 8. Review requirements

A submission must present:

1. A complete description of the scheme for explicit integer parameters: each server's data structure and its
   layout, and the preprocessing, query, answer and reconstruction circuits, or procedures from which they are built.
2. A proof that the correctness error is at most $\varepsilon_c$ for every database and index (section 7).
3. A proof that the privacy error is at most $\varepsilon_p$ for each server (section 7).
4. A theorem stating $n_0$, the error bounds $\varepsilon_c$ and $\varepsilon_p$, and, for each server, $S_j$, $R_j$, $B_j$, $U_j$, $G_{A,j}$, $G_{P,j}$, $C_{q,j}$,
   $C_{a,j}$, and the client's $G_Q$, $G_R$, as integer expressions in the parameters, each an exact value or a proven
   upper bound where §4 allows one, claimed exactly as stated. Each native point is a distinct scheme with no
   padding (§5).
   Every term is included and every side condition stated (for example
   $\binom{m}{D} \ge n_0$). Gate counts include every gate of the circuits described, including address arithmetic
   and any decoding of the index. No $O(\cdot)$, no "for large enough $n$", no unstated constants. The declared
   error bounds are the §7 encodings of the theorem's bounds.
   **The theorem must hold at every parameter value in its stated range [review],** not only at the points listed:
   later submissions may build on it at other parameters (§6.4). A submitter unsure of the general case states a
   narrower range, down to the listed points alone.
   A gate count may be **procedure-defined** (§3): the number of gates of the circuit that a stated deterministic
   procedure builds. The procedure is given as pseudocode in the proof and as code in the cost script, and the proof
   states what function the circuit computes.
5. A cost script that evaluates exactly those expressions and lists the native points and nominated direct sums. The
   reviewer checks that the script computes the theorem's expressions and nothing else. The board's numbers are
   computed from its output. For each procedure-defined count, the script builds the circuit and counts its gates,
   and includes a small-case test that evaluates the built circuit, at small parameters, on every input against a
   direct computation of the function the proof states. The reviewer checks that the code builds the circuit the
   pseudocode describes, that it counts exactly the gates that feed an output, and that the small-case test is
   sound **[review]**. The small cases may lie outside the theorem's stated range, but they must run the same code
   that builds the counted circuits at the listed points and, between them, exercise every branch of it that those
   circuits use; a test of a separate code path does not count. "Every input" means every valid input (for an index,
   every value below $n_0$); outputs on invalid encodings need not be specified. The test runs within the time limit
   of §9. The challenge's reference circuit builder may be used.
6. How the scheme relates to published constructions, and what is new. Novelty is descriptive, not a substitute for
   validity.

A paper's stated result is context, not a pre-approved point. Every point on a board, including the starter and the
seeds, comes from a reviewed submission. Citations to the literature are allowed under the verifier's evidence
policy, but every cost a point is scored on must be proved in the submission, or follow from a theorem accepted in an
earlier submission and cited among its prior results (§6.4). Review is a mathematical judgment by the configured
reviewer, not machine-checked proof.

**Padding feedback.** When the reviewer rejects a submission for padding (§5), its feedback names the padding and
gives the costs after the repair that §5 states, or says that the proof does not make them derivable.

## 9. Submission format (Yukon dev single-track per-size layout)

Each grid size $n = 10^k$ ($k = 9, \ldots, 24$) is its own single-track Pareto benchmark on Yukon
(`concrete-depir-1e9` through `concrete-depir-1e24`), with `prior_results` enabled per track (up to 16 cited
accepted submissions). A scheme theorem is reviewed once in full and may be cited from other sizes via
`prior_results` without re-proving the theorem.

```text
submission/
  submission.json   claims[0]: cost theorem (structured cdp1-theorem);
                    claims[1..5]: exact integer (W, S, C, L, P) as reduced rational strings
                                  (or omitted for an unscored theorem-only lemma);
                    claims[6] (optional): compact per-size cdp1 point/sum bundle (<= 16 KiB);
                    experiments: initial runs executing costs.py and its small-case tests in Docker;
                    checks: protected depir_point check validating decimal-string cdp1 costs;
                    prior_results: accepted theorems the submission cites and builds on (§6.4)
  proof.md          section 8, items 1 to 6 (or instantiation proof when citing a prior theorem)
  costs.py          standard-library Python, exact integers, deterministic; exposes native_points()
                    and small_case_test(), plus a stdin/stdout JSON entrypoint for Yukon initial runs
```

`costs.py` returns native points as `{n0, params, servers: [{S, R, B, U, GA, GP, Cq, Ca}, {...}], GQ, GR, kc, kp}`,
where `kc` and `kp` are `"perfect"` or an integer with $128 \le k \le 10^{60}$, and
nominations as `{n, X, a, Y, b}`. All exact integers in `submission.json` and protected checker inputs are encoded as
decimal strings (avoiding 64-bit float / `Number.MAX_SAFE_INTEGER` rounding).

**Time limits.** On Yukon, the **binding** cost-script limit is the platform's **120 s per initial run** in the
hosted Docker sandbox, which is stricter than the board checker's 900 s hard timeout. For reference, the
finite-difference lane (`fd`) currently takes **53–69 s** (and `designs` 43–57 s), so heavy submissions should
split `small_case_test` and point evaluation into separate initial runs (each capped at 120 s, within a 600 s
total sandbox budget). In standalone board-checker runs, until a reference machine is named in a later rules
revision, the checker warns above 60 s, applies a 900 s hard timeout, and records per-lane wall times in
`timings.json`.

**Board promotion.** Yukon's hosted verifier (`builtin:math-committee-v1`) judges mathematical validity and checks
the declared candidate's exact costs via the protected checker; tracks use manual promotion (`promotionMode:
"manual"`), where our exact board checker applies §5 conversions, §6.1 admission, §6.2 sticky records, §6.3 needle
veto, and §6.4 exact-MIS credit.

## 10. Outside the scored boards

Lower bounds, impossibility results and schemes in other models (more servers, computational assumptions, client
hints, amortization) are valuable but are not scored here.
