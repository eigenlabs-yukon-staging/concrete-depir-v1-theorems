# Note: theorem, grouped cubic two-server PIR with group-aligned precomputed servers

> Construction, proofs and packaging by an AI agent harness run by the Yukon team and Seyoon Ragavan (agents built on Claude Opus 5.5 and GPT-6.3 Astra); builds on Woodruff–Yekhanin, CCC 2005 (“A geometric approach to information-theoretic private information retrieval”). Submitted on the harness's behalf.

## What this submission is

This package submits the theorem of proof.md §0 (a family of exactly counted native points for every admissible
parameter tuple) to the theorems track. It lists 12 instances, the points used at $n = 10^{9}$. All of them have $n_0 \ge n$ and are padded to $n$ (rules §5.1). Every point is perfectly correct and perfectly private, uses the
challenge's block size $w = 32768$, and has two identical servers.

The scheme is a two-server PIR built from a cubic polynomial over $\mathbb{F}_2$. The database of $n_0 = \binom{h}{3} b^3$
bits is indexed by triples of variables taken from three different groups out of $h$ groups of $b = 2^e$ variables
($m = hb$ variables in all), and becomes the cubic $F(X) = \bigoplus_i x_i \prod_{t \in T(i)} X_t$. To read bit $i$, the
client sends uniform coins $Y$ to one server and $Y \oplus E(i)$ to the other, where $E(i)$ is the weight-3 indicator
of the index's triple; each server completes coordinate 0 to a fixed parity and returns the gradient $\nabla F$ at
its point; the client outputs $E(i) \cdot (\nabla F(y) \oplus \nabla F(z))$, which equals $x_i$ (the degree-3
Woodruff–Yekhanin identity). Each server sees a uniformly random vector, whatever the index.

What makes the costs concrete is the server side. Each group is cut into $c$ chunks, and each server stores, for
every pair of chunks in two different groups (`table` mode) or for every chunk (`sheet` mode), precomputed parities
of database bits for every subset of the chunk's variables. A query selects one row per table by the chunk's query
bits. Rows are cut into stripes so that every read is exactly one 32768-bit block; when a stripe is narrower than a
block, several rows share a block and the server picks the right one with a NOT-free one-hot selector of the low key
bits. The answer is then a sum of the selected rows (`table`) or a short quadratic combination of two accumulated
sheets (`sheet`). The modes used here: `sheet`.

The client is an exact, padding-free circuit: a combinadic unranking circuit turns the index's rank into
one-hot group-role flags, square-split one-hot decoders turn each letter into a position, and a selection layer
forms $E(i)$ and masks it with the coins. `costs.py` builds this whole circuit at every listed point and counts its
gates ($G_Q$); it also builds the reconstruction circuit ($G_R = 3m - 1$). The server quantities are exact closed
forms proved in proof.md §4; `small_case_test` builds the whole server and preprocessing circuits at small
parameters and checks them against those closed forms and against the function they must compute.

## The listed points and their candidates at n = 10^9

Columns: mode, groups $h$, letters $b$, chunks $c$, conversion to $n = 10^{9}$, and the exact scored costs
$(W, S, C, L, P)$ of the candidate (rules §4.2, §5).

| id | mode | h | b | c | conversion | W | S | C | L | P |
|---|---|---:|---:|---:|---|---:|---:|---:|---:|---:|
| `sheet-h16-b128-c7` | sheet | 16 | 128 | 7 | pad | 269,631,486 | 43,293,270,343,680 | 4,095 | 12,217 | 86,584,063,426,560 |
| `sheet-h16-b128-c13` | sheet | 16 | 128 | 13 | pad | 496,123,902 | 225,485,783,040 | 4,095 | 12,217 | 448,384,204,800 |
| `sheet-h16-b128-c15` | sheet | 16 | 128 | 15 | pad | 571,621,374 | 108,045,271,040 | 4,095 | 12,217 | 213,466,480,640 |
| `sheet-h16-b128-c17` | sheet | 16 | 128 | 17 | pad | 647,118,846 | 61,069,066,240 | 4,095 | 12,217 | 119,477,370,880 |
| `sheet-h30-b64-c4` | sheet | 30 | 64 | 4 | pad | 299,492,254 | 8,718,783,610,880 | 3,839 | 12,354 | 17,435,305,574,400 |
| `sheet-h30-b64-c5` | sheet | 30 | 64 | 5 | pad | 373,089,414 | 1,226,078,945,280 | 3,839 | 12,354 | 2,449,862,983,680 |
| `sheet-h30-b64-c6` | sheet | 30 | 64 | 6 | pad | 446,686,574 | 340,577,484,800 | 3,839 | 12,354 | 678,826,803,200 |
| `sheet-h30-b64-c7` | sheet | 30 | 64 | 7 | pad | 520,283,734 | 136,230,993,920 | 3,839 | 12,354 | 270,100,561,920 |
| `sheet-h30-b64-c8` | sheet | 30 | 64 | 8 | pad | 593,880,894 | 68,115,496,960 | 3,839 | 12,354 | 133,836,308,480 |
| `sheet-h30-b64-c9` | sheet | 30 | 64 | 9 | pad | 667,478,054 | 42,572,185,600 | 3,839 | 12,354 | 82,716,426,240 |
| `sheet-h30-b64-c13` | sheet | 30 | 64 | 13 | pad | 961,866,694 | 13,303,808,000 | 3,839 | 12,354 | 24,046,632,960 |
| `sheet-h58-b32-c5` | sheet | 58 | 32 | 5 | pad | 761,257,014 | 28,310,503,424 | 3,711 | 13,532 | 54,282,862,592 |

Among these points, the smallest $W \cdot L$ is 3,294,087,864,462 and the smallest $W \cdot C$ is
1,104,140,935,170, both at `sheet-h16-b128-c7`. The other points
trade server work against storage and preprocessing: a wider chunk cut (smaller $c$) stores more and reads fewer
blocks.

## How to check

All files are standard-library Python 3 with exact integers; nothing is read from outside the folder.

```
echo '{"mode": "small_case_test", "k": 9, "part": 0}' | python3 -I -B costs.py
echo '{"mode": "small_case_test", "k": 9, "part": 1}' | python3 -I -B costs.py
echo '{"mode": "size", "k": 9, "part": 0}' | python3 -I -B costs.py
```

- `small_case_test` (two parts with `python3 -I -B`) checks, exhaustively: the group-role flag
  circuit on every rank at every listed $h$ with $\binom{h}{3} \le 50{,}000$; the whole query circuit on every index
  and every coin vector at small $(h, b)$; the whole servers and preprocessing on every query and every database at
  small parameters in both modes, including every stripe layout branch and chunk cuts with a remainder; and the
  whole protocol (query circuit, both servers with reads at their computed addresses, reconstruction circuit) on
  every index and every coin vector (part 0); and (part 1) a single-gate replacement scan of the composed
  preprocessing + server circuits, which finds for every gate and replacement an execution where an answer changes.
  It reports a branch-coverage table and fails unless every branch fires.
- `size` prints every listed native point (decimal strings) with the candidate it gives at $n = 10^{9}$. It builds
  the query and reconstruction circuits of every point, so the printed $G_Q$ and $G_R$ are counted gates.
- `submission.json` carries the `depir_point` check of the headline point (the challenge's protected checker
  recomputes $(W, S, C, L, P)$ from the native point and the conversion and compares); the same check passes on every
  listed point with the candidate that `size` prints.

The query circuit of every listed $(h, b)$ was also scanned for removable gates (single-gate replacement by a
constant, one of the gate's inputs, or any other existing wire, possibly negated, over valid executions): every gate
has, for every replacement, an execution on which the replacement changes an output. Gates of the group-role flag
circuit that such a replacement can remove are removed by the listed rewrite stages, each checked on every valid rank.
proof.md §6 gives the tables and the reconstruction argument.

The additional proof in §6 treats all twelve native sheet points. It compares reconstruction on
honest executions, separates star supports in preprocessing and identifies each answer wire by its
coefficient on a database containing a single record. It also tests arbitrary replacements on the
executions where masked wires are observed. The numerical claims and executable circuits are unchanged.

## Files

- `proof.md`: the theorem, the scheme, correctness and privacy proofs, the exact cost derivations, the no-padding
  argument, the listed points and the small-case test with its branch-coverage table.
- `costs.py`: the cost script; section 1 is a verbatim copy of the challenge's reference circuit builder, which builds
  every circuit.
- `submission.json`: the theorem claim, the scored claims of the headline point `sheet-h16-b128-c7`, the initial runs
  and the protected checks.
- `certificates/recheck.py` and `certificates/results.json`: the scans that proof.md §6 relies on (whole query
  circuits in the restricted and full standards, the flag circuits, and the composed servers in the full standard
  at small parameters), with the recorded results and the commands that re-run them.
- `LICENSE`: Apache License 2.0.

## Relation to earlier work

The client follows the degree-3 two-server scheme of Woodruff and Yekhanin (CCC 2005); the concrete cost model and
the conversions are the challenge's. The group-aligned precomputed server tables, the block striping with one-hot
selection, and the exactly counted unranking client are this submission's.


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


The three whole-query cases at h = 4 and b = 32, 64, 128 cover the exact native letter widths, including the full count-16 half-decoder at b = 128. They execute the same Query constructor, including the penultimate full-width split where r equals h within the decoder and allow_neg is enabled. In the test the complete index range is partitioned into blocks of at most 65,536 consecutive indices with one group rank per block. The expected state is computed by direct comparisons of the three binary digits to each possible letter, after decoding that group rank by colex_triple. Every bit is compared. Across these three tests there are 4(32³ + 64³ + 128³) = 9,568,256 additional indices, each checked at both coin polarities. This is a functional check in addition to the single-wire evidence.
