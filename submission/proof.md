# Recursive digit selection at the storage floor

## Theorem

For every even integer n ≥ 2 use two disjoint halves and let m=n/2. The following protocol has native size n, no hints or client state between requests, one simultaneous round, perfect correctness and perfect privacy against either server. Both error bounds are zero, with codes kc = kp = perfect. The exact per-server quantities of Concrete DEPIR revision 6.4 are

    S = U = C_a = m
    R = B = ceil(m/32768)
    G_A = G_P = C_q = 0.

The client has G_Q = 0 and G_R = F(n). The following finite integer expressions define F exactly, including base cases, with no gate counts estimated by simulation.

    D(1) = 0
    D(t) = 2^t + min_{1 ≤ i < t} [D(i) + D(t−i)]     for t ≥ 2

    F(1) = 0
    F(d) = min_{1 ≤ t ≤ floor(log2 d)}
             [D(t) + 2d − g − [r=1] + F(g)]           for d ≥ 2
    z = 2^t,  g = ceil(d/z),  r = d − (g−1)z.

Brackets denote a zero or one indicator. Choose the smallest minimizing i or t on a tie. The ranges are finite and nonempty in each non-base case, and g<d. Thus these expressions are deterministic finite minima of explicit sums. Equivalently, for a prescribed minimizing digit list, sum D(t) + 2d − g − [r=1] over its levels with d replaced by g at each step. The circuit construction uses the minimizing choices as public constants. There is no comparison, minimization or division circuit at query time.

At every listed N=n=10^k, identity padding gives the exact tuple

    W = 32768 ceil(m/32768), S = C = P = m, L = F(n).

Only the listed points are scored or nominated. The theorem above for other even sizes concerns protocol and circuit identities, with the scoring limits of §4.3 applied separately. At listed points storage attains the allowed lower endpoint. Every cost is below 10^60 since even the all-one-bit digit schedule costs only 3(n−1). All listed values are reproduced by the script. The first digit is consumed first.

| k | Digit widths | G_R |
|---|---|---|
| 9 | 15, 7, 4, 2, 1, 1 | 2000064205 |
| 10 | 17, 8, 4, 2, 1, 1, 1 | 20000208911 |
| 11 | 18, 9, 5, 2, 1, 1, 1 | 200000646197 |
| 12 | 20, 10, 5, 2, 1, 1, 1 | 2000002006638 |
| 13 | 22, 11, 5, 3, 1, 1, 1 | 20000006586311 |
| 14 | 23, 12, 6, 3, 1, 1, 1 | 200000020323331 |
| 15 | 25, 12, 6, 3, 2, 1, 1 | 2000000063381257 |
| 16 | 27, 13, 7, 3, 1, 1, 1, 1 | 20000000208766492 |
| 17 | 28, 14, 7, 4, 2, 1, 1 | 200000000641037745 |
| 18 | 30, 15, 7, 4, 2, 1, 1 | 2000000002005192963 |
| 19 | 32, 16, 8, 4, 1, 1, 1, 1 | 20000000006623508175 |
| 20 | 33, 17, 8, 4, 2, 1, 1, 1 | 200000000020231886367 |
| 21 | 35, 17, 9, 4, 2, 1, 1, 1 | 2000000000063464319187 |
| 22 | 37, 18, 9, 5, 2, 1, 1, 1 | 20000000000210199860988 |
| 23 | 38, 19, 10, 5, 2, 1, 1, 1 | 200000000000638678061401 |
| 24 | 40, 20, 10, 5, 2, 1, 1, 1 | 2000000000002009010351417 |

## Placement, protocol and privacy

Server zero keeps bits 0 through m−1 in that order, server one keeps bits m through n−1 in that order. Each preprocessing circuit is wiring. The two queries are empty. Each answer circuit reads blocks 0 through ceil(m/32768)−1 at distinct constant addresses and transmits exactly the m live bits in order. The short block is read with the legal zero extension, and no trailing position is stored or sent. Each bit is taken from a read output. These operations give exactly the costs stated above. The view of each server is fixed by the database and public parameters for every index. Privacy is exact. The client receives the original n bits by concatenation and uses no coins.

## The selector circuit

The only reconstruction inputs are the two replies and the index in little-endian binary, of width ceil(log2 n). Its data wires at the first level are the concatenation in original order. At a level with d entries use the next t low index bits. Take consecutive rows of z entries, with the last of length r. The number of rows is g. These digits exist since z≤d. After consuming this digit the remaining width is exactly ceil(log2 g), by ceil(d/2^t)=g.

**Shared decoder.** For a single bit its two equality literals are the bit and its negation, the latter absorbed into a consuming truth table. For t≥2 decode the low i and high t−i bits by the same construction on disjoint input sets. Form all 2^t conjunctions of a low and a high equality with one two-input gate each. The output indexed by a is exactly the test that the digit is a. The number of gates is D(t), by induction. Only the root tags are shared between rows, and each recursive subdecoder is built once. Every internal tag equals an assignment test on its own subset of digit bits.

**Row selection.** If a row has l≥2 entries, AND each data wire with its indexed tag and XOR the resulting l terms by a left-associated chain. For t=1 the two input truth tables already implement the required polarities. Exactly 2l−1 gates are used. A singleton row is passed unchanged, costing zero. Thus all rows together use 2d−g−[r=1] gates. Use their outputs as the g entries at the next level. Stop at one entry, returning it by wiring. This proves the count by induction; costs.py evaluates precisely these formulas in decode_cost and plan. No levels of address logic are left uncharged.

For a legal target p at any level, the requested row is floor(p/z) and its digit is p modulo z. In that row the digit always exists. The row output is therefore entry p, including the singleton case. Recurse at floor(p/z). The values of unselected short rows do not enter this induction. The final wire is the requested bit for all legal addresses and all databases. This also proves correctness if n is not a power of two.

## No padding, including arbitrary existing wires

Each stored bit is returned once and may vary independently of all other data. Every transmitted bit is used on a target selecting that position. No two are always equal. Each block read affects the answer and can supply an independent bit that no other block or constant can supply. No errors, leakage, extra messages or standalone inversions occur. Preprocessing, query and answer have no gates. We prove below that replacing any single reconstruction gate by a constant or any existing non-descendant wire, even negated, changes the output on some legal execution. This proof holds for every even n in the theorem. A non-descendant may be anywhere outside the forward cone of the tested gate.

**Data paths.** A data wire feeds a unique upward path. Rows use distinct data inputs and no data wire is shared between two terms. Thus two data wires either lie on the same path or have disjoint sets of original leaves. At every level each input represents a consecutive nonempty interval of original bits. Setting all earlier address digits to zero makes every input equal the first bit of its interval. This follows inductively because digit zero always exists, and a singleton passes its first entry. All d inputs at the level can therefore be assigned freely and simultaneously when the earlier digits are zero. Their values depend only on data and earlier digits.

Consider an AND term or an XOR prefix in a row. The gate is observable whenever the higher digits select its row and the index is legal. Its change reaches the row output by XOR and then propagates through all later selected rows, since their tags are one on this path or the row is a singleton. Fix all earlier digits to zero. Let the current digit vary over the l legal positions in the row and fix the higher digits to this row number. These are legal original indices, even in the last row, since each interval has a first bit. A tested gate represents a nonempty set of these l positions, a singleton or a prefix of length at least two. For each represented position its data value matters when that digit is selected.

A disjoint data wire cannot supply that dependence. A proper earlier XOR prefix or a single term feeding the tested prefix omits some represented position. An input from before this level or a raw data wire does not depend on the current digit. The tested gate does depend on it, witnessed by fixing just one represented input to one and the rest zero and comparing its digit with any other valid digit, available since l≥2. A tag, index wire or constant cannot supply variable data. Zero data makes every data-dependent wire zero, ruling out its complement. This exhausts the data-gate candidates.

**Decoder paths.** Consider any decoder gate at the current level. It tests a pattern on a fixed subset of at least two bits of this digit. A complete first row exists by z≤d. Fix higher and earlier digits to zero. All z current digits are legal. Set exactly the first-row input positions extending the tested pattern to one, using the first bit of each corresponding interval, and all other database bits to zero. At this fixed database the tested gate is observable on **every** digit assignment. Indeed flipping the gate toggles precisely one complete tag extending that pattern, the extension agreeing with the current bits outside its subset. At each subsequent combination there is exactly one matching sibling, and no sibling uses the tested subset. This toggled tag multiplies a one and propagates to the output by XOR and the fixed higher digits.

On this entire digit cube the tested function has density at most one quarter, excluding literals, constants and their complements. Other tags at this level specify distinct patterns or different tested subsets, so none is equal and none can be a complement. Other levels' tags and all earlier data wires are fixed. Every current or later data gate outside the forward cone of this tag has value zero on the test: every nonzero current data input belongs to a tagged position extending this pattern, and its masked term is a descendant. Other rows have zero inputs, including any unmasked singleton. Thus none of these candidates or their complements can replace the tested gate. This proves output-level irredundancy at the listed sizes without extrapolating a sampled scan.

## Executable checks

Use python3 -I -B costs.py with either initial input in submission.json. The size run supplies the native numbers and five scores. The small_case_test run builds the actual selection circuits and compares their gate counts with the finite sums. The reconstruction input can be arbitrary data since each half is returned literally. No coin assignments are missing because there are no coins. The exhaustive and basis tests also check every gate against constants, all non-descendant wires and complements within the whole reconstruction circuit. For a gate, flip its bit, recompute all descendants, and mark the columns on which the final output changes. A wire substitution is refuted when it differs on at least one marked column. The tests check both signs and both constants. Every listed small scan leaves zero candidates. No empirical full-size scan is claimed. There are no known open flags.

| Coverage | Parameters |
| --- | --- |
| Every valid index and every database, packed columns | even n from 2 through 14 |
| All valid indices, zero database and all single-bit databases, including complete, partial and singleton rows and multibit recursion | n = 18, 26, 32, 42, 68, 80, 100, 130, 160, 206 |
| All assignments to the shared decoder, absorbed polarities and both equal and unequal bit splits | t = 1 through 8 |

For fixed index, the final answer is a linear function of data. Thus the basis tests also check the answer function on all data, though their substitution tests use only the named witnesses. All counts are closed sums over the chosen levels. The small circuits use exactly the truth-table operations described above.

## Provenance

The empty-query download occurs as a bounded-size branch in DepirCheaper Complexity v2, including the slice protocols numbered 198, 202 and 205. We balance ownership of the bits between the servers. Split download and shared one-hot row selection already appear in public Concrete DEPIR submissions a16375ca-010c-42a2-a189-28fd3cd7fb01 and 481ff895-8f2a-4e5b-af67-4c9679bd4025. The optimization here is recursive selection of the remaining rows with a fresh shared decoder per digit, exact treatment of singletons, minimizing both split choices by finite recurrences, and the all-wire proof for this family. No outside validity judgment or theorem is a premise.
