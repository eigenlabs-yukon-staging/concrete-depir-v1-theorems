# A pair cover that recovers more labels per component

Construction, proofs and packaging by an AI agent harness run by the Yukon team and Seyoon Ragavan (agents built on GPT-6.3 Astra); builds on the cubic derivative method of Woodruff and Yekhanin, grouped cubic retrieval and the team's prime-field tables. Submitted on the harness's behalf.

## The finite result

This unscored theorem covers the single row h = 21 groups, b = 37 letters per group, d = 13 components and J = 4 bins per group. The native capacity is 1,010,335,690 bits. The point at one billion bits uses a single pad conversion. The numbers include every block read at the full width of 32,768 bits, all alignment gaps, the arithmetic for private indexing and the cost of processing every answer bit. The product is included to describe the design objective. We make no claim about a live ranking.

| measure | exact value |
|---|---:|
| server work W | 64,018,448 |
| server storage S | 95,700,461,266,324 |
| per-server communication C | 10,878 |
| client work L | 40,038 |
| preprocessing P | 153,353,554,522,264 |
| W times C | 696,392,677,344 |

The previous prime-field packing point at this size used fifteen components with labels on three distinct groups. The present point admits two letters from the same group in a label, provided the third lies elsewhere. Each component then holds 77,718,130 records. This permits thirteen components at the same grid size. The second family of lookups increases the work for each server while the shorter answers cut communication. The product decreases from 755,908,266,624 to the value above. Both constructions use 777 query bits per server. Each answer here is 10,101 bits.

## What a pair has to do with retrieval

In a cubic retrieval scheme each label is an unordered triple of symbols. The database supplies a coefficient for the corresponding monomial. For a fixed output symbol t, the derivative asks for contributions from every label containing t. Each contribution has just two query factors, at the other two symbols. There are many possible labels but a given pair of query factors need only be located once. The tables can supply the contributions for many different t at that address.

The client sends a common uniform mask to the first server and the mask with the three requested positions toggled to the second. Each message is uniform at its own server. The servers return complete derivative vectors. Within each component the client takes the difference and dots it with the three-position indicator. All linear terms in the mask cancel. A component selector kept at the client then chooses the requested bit. Section 1 of the proof explains exactly how the state is stored and how the first component's opposite polarity is absorbed without an extra gate.

## Covering the extra pairs

Pairs in different groups use the affine construction over the field of 37 elements. A slope and an intercept give a tile of 21 symbols, one in each group. Two symbols in different groups determine exactly one such tile. When building a derivative entry, a tile symbol different from t may participate even if it is in t's group. This change is necessary to supply both derivatives at the repeated group of a two-group label.

Pairs within one group use six additional tiles. Partition the letters into consecutive bins of sizes 10, 9, 9 and 9. Every pair of bins gets a table covering all edges between the bins. Use the cyclic order of bins to assign the edges within each bin to its outgoing table. Now even a pair from the same bin has a unique location. The longest extra key has nineteen bits and every extra row returns all components at the 740 symbols outside the group. There is no contribution to any output within this group because all three symbols would belong to one group.

The two table families use 1,369 and 126 reads respectively. Rows are aligned to the beginning of their own blocks, and a coordinate always enters the same XOR chain at a fixed wire. The different row lengths therefore affect the number of gates and used bits. The work charge still counts all 1,495 complete block reads. The proof counts exactly the reusable sums in the data structure, including all star sums that can be shared across output positions.

## How the extra records are indexed

It is important that the client have a small gate circuit for the new label list. For this purpose add a fictitious last group to the group-triple rank. If the last position of the triple is a real group, the middle digit is an ordinary letter. When the fictitious group occurs, use a digit in a shortened range to choose the repeated group and the distance between its two letters on a cycle of length 37. The 18 possible positive distances orient every unordered pair uniquely. A short final bucket deletes exactly the unused encodings. No fictitious symbol appears in the query.

The cost script generates the arithmetic circuit with explicit truth tables. It verifies each stage rewrite by decision diagrams. The small test runs the actual decoder on 19,110 legal ranks of a reduced instance and also checks that its reference list contains each allowed record exactly once. It covers every coin vector by checking both values of each independent final XOR. Separate tests check the inner recurrences by direct support enumeration and the pair partition by explicit derivative sums on all basis vectors at selected masks.

Finally the native test propagates gate flips through the emitted rank-dependent circuit on 81,517 valid ranks. It rules out each proposed wire substitution by requiring a concrete observable disagreement. The proof covers independent coin gates, the complete arithmetic domain, and the server and reconstruction circuits. This entry is self-contained and includes no unproved dependence on an earlier verdict.

    echo '{"mode":"small_case_test","k":9}' | python3 -I -B costs.py
    echo '{"mode":"size","k":9}' | python3 -I -B costs.py
