# Conic letters and two-colour contractions

## 1. Finite theorem and exact quantities

All claims concern exactly the rows below. There are no other parameter choices in the theorem. In each row the database has N = n0 = 10^k bits. Each group has b = 2^e letters. There are h groups, m = hb coordinates, K = ceil(N/b³) group triples and J selected group pairs. The column p is a binary polynomial encoded coefficient of degree zero first (the constant coefficient is the least significant bit). Uflag and A count gates in two explicit query subcircuits. The model is Concrete DEPIR revision 6.4. All divisions marked ceil or floor are integer operations in circuit generation.

| k | e | h | K | p | Uflag | A | J |
|---|---|---|---|---|---|---|---|
| 9 | 8 | 9 | 60 | 283 | 217 | 231 | 14 |
| 10 | 9 | 9 | 75 | 515 | 272 | 153 | 16 |
| 11 | 10 | 10 | 94 | 1033 | 340 | 208 | 18 |
| 12 | 11 | 10 | 117 | 2053 | 418 | 219 | 20 |
| 13 | 12 | 11 | 146 | 4105 | 531 | 281 | 24 |
| 14 | 13 | 12 | 182 | 8219 | 660 | 576 | 28 |
| 15 | 14 | 13 | 228 | 16417 | 809 | 424 | 32 |
| 16 | 15 | 13 | 285 | 32771 | 980 | 433 | 36 |
| 17 | 16 | 14 | 356 | 65579 | 1214 | 879 | 42 |
| 18 | 17 | 15 | 445 | 131081 | 1510 | 608 | 49 |
| 19 | 19 | 9 | 70 | 524327 | 257 | 363 | 15 |
| 20 | 20 | 10 | 87 | 1048585 | 312 | 343 | 17 |
| 21 | 21 | 10 | 109 | 2097157 | 393 | 357 | 20 |
| 22 | 22 | 11 | 136 | 4194307 | 498 | 436 | 23 |
| 23 | 23 | 12 | 170 | 8388641 | 622 | 522 | 27 |
| 24 | 24 | 12 | 212 | 16777243 | 753 | 756 | 30 |

The protocol below has zero correctness and privacy errors (both codes p for perfect). Put w = 32768, D = J b² and a = floor(e/2). Define d(1) = 0 and d(t) = 2^t + d(floor(t/2)) + d(ceil(t/2)) for t ≥ 2. Both servers have identical quantities

- S = N, R = B = ceil(N/w), U = N, G_P = 0,
- G_A = 4(N + D) − 2, C_q = m − 1, C_a = m.

The client's counts are

- G_Q = Uflag + A + h [d(a) + d(e−a) + 2^a] + 2m − 1,
- G_R = 3m − 1.

Only Uflag and A are procedure-defined. Their entire gate lists are built and counted. All other counts are closed forms. At the grid size the pad conversion is the identity, with W = wR + G_A, S = P = N, C = 2m − 1 and L = G_Q + G_R. All N satisfy the storage floor and ceiling.

## 2. The address code

Use bits in increasing order of significance. Write the index i as r b³ + x + by + b²z by wiring. In particular 0 ≤ r < K. Since K ≥ 2 and (K−1)b³ < N ≤ Kb³ the number of index wires is 3e + ceil(log2 K). Take the first K triples (u,v,w') with 0 ≤ u < v < w' < h in increasing order of (w',v,u). Here h is the least integer with binom(h,3) ≥ K. Swap the first and last triples. Denote the resulting list by T. Thus the possibly incomplete final rank gets (0,1,2). Every group occurs in at least one of the first K−1 triples. The complete triples originally inside the first h−1 groups retain all but possibly one triple, and the swapped-in triple contains the last group. These finite facts are also asserted by shape.

Represent x,y,z by the corresponding power-basis elements of the field F₂[X]/p, with α the residue of X. The script takes the first odd monic polynomial of degree e in integer order having no monic odd divisor of degree 1 through floor(e/2). A reducible polynomial of nonzero constant term has such a divisor. Polynomial remainder uses leading-bit cancellation. Thus the finite search and the displayed values of p certify the fields without any circuit cost for choosing them.

Assign letters f_j by the following binary linear forms over the field.

    f_0 = x, f_1 = y, f_2 = z
    f_j = x + α^(j−3)y + α^(2j−6)z   (3 ≤ j < h).

These are the finite evaluations of x + ty + t²z, including t = 0, together with the leading coefficient z and the middle coefficient y. The nonzero evaluation arguments are different since h ≤ e+3 and 1,α,…,α^(e−1) are basis elements. Every three letters determine (x,y,z). Three finite evaluations interpolate a quadratic. With z and two finite evaluations, subtract the known quadratic term and interpolate a line. With y and two finite evaluations use distinct squared arguments, since squaring is injective. With y,z and a finite evaluation solve directly for x. Consequently every full rank realizes every letter triple exactly once, and the truncated rank is injective too.

Set E to the indicator vector on m coordinates whose three ones are at j b + f_j for j in T[r]. The groups recover the rank and the letters recover all three digits. In particular the support map is injective. Each coordinate belongs to some support because each group occurs at a full rank.

## 3. Protocol and proof

Preprocessing stores the input bits consecutively without extra entries. Each server reads blocks at hardwired addresses 0 through R−1 exactly once each, ignoring the unstored trailing zeros in the last block. Only those read outputs supply database wires. Write d_s for the data at index s. Define the formal square-free cubic

    F(Y) = Σ_s d_s ∏_{u in supp(s)} Y_u

over the binary field. The client draws m−1 independent fair coins Z, retains E and sends Z to server 0 and Z XOR E[1:] to server 1. Each server prepends one bit to its query, the parity of the received bits XOR its server number. The first completed query Y has even weight. The second is Y + E since E has odd weight. Each server returns the m formal first partial derivatives of F at its completed query. The client dots E into the XOR of the two replies.

For a monomial on three coordinates u,v,l the dot product with its gradient difference has three terms of the form E_u [Y_v Y_l + (Y_v + E_v)(Y_l + E_l)]. The mixed terms cancel in equal pairs, leaving three copies of E_u E_v E_l, hence one copy. Linearity gives F(E), equal to d_i by injectivity and common weight. This is an identity for every legal input, database and coin tape. Each marginal query is uniform on all m−1 bit strings, since the shift is a translation by a fixed vector for that index. Storage is index-independent and there is no other communication or state. This proves perfect one-server privacy for the full local view.

## 4. Exact circuit recipes

**Query.** Gate tables are integers whose bit 2u+v is the output on (u,v). All nodes are two-input gates. The procedure for Uflag is to take the literal RANKS entry for k in costs.py, append one gate per (table,left,right) in order after the binary rank input wires, and expose the listed output wires in group order. This is a fixed gate list, with no data-dependent access. verify_rank first simulates the list in parallel over all K possible ranks using bit r for rank r. It compares output j with the explicit membership column [j in T[r]], then walks backward from all outputs to check every gate is used. rank_scan separately checks wire order and output observability. The lists were chosen by simplifying membership tests offline. Their truth tables, not the optimization process, specify their required function.

For A, form each row of the letter maps in group order and low output bit first. A row for group j ≥ 3 starts with the corresponding bit of x. Append each y or z input whose shifted basis monomial modulo p contains that output bit, in increasing input position order. For each row start from the first wire and XOR in one listed input at a time. Reuse a previously built prefix whenever the subset of inputs already has a wire. The first three groups are wiring. The routines letter_masks and letters implement this procedure. Induction along each row gives precisely the specified linear forms. Every gate occurs on a path to a requested bit. Both procedure counts in point count the actual gates, including all binary additions in the field maps.

For a t-bit word, build equality literals to all its values. One bit needs no gate as polarity is absorbed in the consuming binary gate. Otherwise recursively decode the low floor(t/2) and remaining bits and AND every pair, proving the recurrence d. Per group split the letter into a and e−a bits. Decode both parts. AND each of the 2^a low literals with that group's active flag and combine each such result with every high literal by AND. This gives b final support wires. The extra m−1 XOR gates translate the second query. The client uses the already computed support as local state. Reconstruction takes one XOR and one AND per coordinate followed by an XOR chain of length m−1. These give the two client counts.

**Answers.** Colour groups 0 and 1 red, 2 and 3 blue, and j ≥ 4 red for even j and blue otherwise. On a sorted triple select the first pair of equal colour in the order first-second, first-third, second-third. A pair always exists. J counts distinct selected group pairs among the full triples, computed by pairs and npairs. The last triple selects (0,1), which already occurs via (0,1,3). Thus exactly D = J b² different pairs of actual coordinates are selected, as each full rank realizes every assignment and no further pair is introduced by truncation.

Prepending parity takes m−2 gates, changing the first XOR to XNOR for server 1. For each selected coordinate pair (u,v) form Y_u Y_v once. For every record with this pair and remaining coordinate l, feed d_s Y_u Y_v into the output sum for l. Also form d_s Y_l and XOR these terms within each pair to obtain H_uv. Feed H_uv Y_v into the sum for u and H_uv Y_u into the sum for v. This partitions exactly the derivative terms. All XOR lists use left-associated chains in insertion order, records in increasing s and pairs in first-occurrence order. Every output list is nonempty. Counting in order gives

    (m−2) + D + N + N + (N−D) + 2D + (N+2D−m) = 4(N+D)−2.

## 5. Padding and scope of the certificates

All data bits are used, including the last one, and all addresses are distinct constants. Evaluating the protocol at record s retrieves d_s, so neither its stored copies' contents nor its monomial is fictitious. Each query has independent uniform bits and the parity completion uses all of them. Toggling a transmitted bit changes a coordinate product on some record containing it, as the other factor can be set to one independently of the parity coordinate. Every reply coordinate is selected for some index. Two reply coordinates differ on some execution by taking a single nonzero record containing the first coordinate. Their products are then different or the second is zero. Any assignment to fewer than m coordinates of the completed query is possible by adjusting an unused bit. No extra mechanism introduces failure or leakage.

Here is the output-level certificate at every listed size for constants, either own input, and their negations, including the two server circuits and reconstruction. All circuits have no unary NOT nodes.

* rank_scan exhausts all ranks. At a gate it flips the gate, recomputes its descendants and ORs the output differences. This mask gives exactly the ranks at which a changed bit matters. On it the gate takes both values and disagrees somewhere with every non-descendant wire and its complement, including rank inputs. The test checks all flag outputs together. Any change in a group flag alters the support in that group for every letter assignment. Even if only position zero changes, the support is an output retained by the client.
* The letter prefix XORs have distinct nonempty supports and combine independent inputs. On a full rank activating the corresponding group, every low input assignment is possible. A changed prefix propagates down a single path to any particular final row that uses it, since a row adds only primary inputs. The decoder uses the entire letter. Every internal decoder AND sees all four input pairs on a full rank activating the group. A changed partial equality can be propagated by taking the matching sibling on each remaining split. The gate combining a low equality and the active flag sees both flag values and both equality values independently, since each group also misses some full rank. These facts follow directly from the complete triples on h−1 groups, minus at most one triple, and h ≥ 9. The last ANDs and translation XORs are exposed, with all four input pairs attainable. A gate flip in the decoder changes some support output. All positions except zero are also visible in the translated query.
* Each AND in the server products admits all four input pairs. For a shared H_uv choose one record in its nonempty list, use its independent data bit and the third query bit, and set other records to zero. Distinct terms within a pair use disjoint data. Distinct terms in one final sum also use disjoint data, since a record contributes only once to that coordinate. Each side of any XOR in such a list can therefore be set independently, choosing the at most four necessary query factors to be one. A change propagates along the XOR chain. For a pair sum it suffices to set an endpoint bit to one as well, and for a shared product set one data bit to one. In each case there is only one path from the changed value to the selected output. For a parity gate, each input combination is possible on the transmitted wires. A change reaches Y_0. Set a single record containing coordinate zero to one and choose one partner bit to be one so that the other partner output changes. The parity chain starts at transmitted positions 1 and 2. Both are in group zero, so a partner in another group can be selected freely even with the prefix parity condition and the current input fixed. For a final parity gate still choose the partner different from the current wire and adjust a different prefix bit.
* For reconstruction, choose a target containing v and set only its data bit to one. The two answer bits at v then have the possible pairs (0,0),(1,0),(0,1), sufficient to refute both constants and all four signed input replacements of XOR. The difference can take either value with E_v = 1. With E_v = 0 choose as target a different letter at v's group within the same full triple, changing one of the two partner letters too and retaining the other. With only the original record nonzero the difference at v can now be one or zero by choice of the retained partner bit. Thus all four input pairs at the AND are possible. For any coordinate v one can make just its summand one by choosing only a target record containing it and setting the two partner query bits equal and the v bit opposite. This gives (1,0),(0,1) at every sum split and zero data gives (0,0). Each change propagates down the remaining XOR chain.

### Arbitrary existing wires at real size

The argument below extends the own-input test to any non-descendant wire or its negation within the same circuit. A gate's **care set** means the legal inputs on which flipping its bit changes some circuit output. A substitute must agree on that entire set. In particular, examples may be chosen separately for each proposed substitute. The query outputs include the retained state E. The two answers and reconstruction are separate circuits with exactly the inputs specified above.

**Query.** Distinguish these types of wires.

1. Rank-only wires include the primary rank bits. For a rank gate the exact mask computed by rank_scan is a subset of its care set for every letter and coin assignment at each included rank. It rules out all rank-only substitutes, both signs. The observed bit takes both values across those ranks. At least one such rank is full. Every letter-only wire varies there, including the nonempty prefix parities and ungated decoder equalities. Coins and outgoing masked bits vary too. Each guarded wire can be zero at every rank. Indeed such a wire requires a particular low half of a letter. At the last rank the active letters are x,y,z and N−(K−1)b³ ≥ 2b² in every table row, so even z takes values 0 and 1 with different low halves. A guarded wire therefore cannot supply the required one everywhere on a rank where the gate must be one, or its complement everywhere on a rank where it must be zero.
2. For an XOR prefix of the letter network fix a complete rank activating a group whose row uses the prefix. All digit words are available and the gate is observable on all of them, by the single-path propagation argument. The distinct nonzero binary linear masks of the prefix dictionary and primary wires give distinct balanced functions. Decoder wires on this rank are either constant or have one-density at most 1/4 since both half lengths are at least four. Neither sign can agree with the balanced linear form. The coins remain independent.
3. An ungated decoder equality of at least two bits is observable on every digit word when the corresponding group is active. A matching continuation exists through each later split even if the equality is false. On a full activating rank, compare this event with all other equalities. Within a group two different patterns or two different tested bit sets give distinct events since the entire letter is free. They are never complements by density. Another group's letter is independent, and linear and rank-only substitutes are excluded by density and nonconstancy. The guarded version of the very same low equality is a descendant. A guarded low equality or support wire itself is observable even when the group is inactive, via the unique matching high word or its direct output. Thus the corresponding ungated equality is ruled out by a full inactive rank. There is just one copy of each guarded equality. Finally every translated query bit is itself an output and is the only gate using its particular coin. It differs from that coin by a nonconstant support bit.
   
**Answers.** To test a parity prefix (including the final parity), take only a single nonzero record s containing coordinate zero and set both its partner query bits to one. Flipping the prefix flips the completed bit and affects an answer. Every other data calculation on these inputs is zero, constant, a query bit, or a product of query coordinates. Any product using the completed bit is a descendant of the prefix. The first two transmitted coordinates belong to group zero and both are free in this test. With other transmitted bits fixed, the prefix is XOR or XNOR of these two free bits. Neither sign of a constant, literal or product can give this function. A shorter parity prefix is distinguished separately by toggling a later bit of the tested prefix. For that comparison choose the record so its two partners avoid that bit, possible by varying letters at a full rank. This also covers products or sums containing data wires that are zero on this restriction.

For a shared product Y_u Y_v take just one incident record s nonzero. A flip then changes the l output on every assignment. Other products on this restriction are distinct query monomials unless they contain the contribution of s to that same output, in which case they are descendants. The only nonzero data coefficients contributed by s are 1 at its raw wire, Y_l in the pair chain, and the three distinct quadratic monomials in the derivative terms and sums. In any one derivative sum s occurs at most once. The two parity-prefix inputs at positions 1 and 2 need not be fixed here. Every two specified query coordinates are independent, making each pair product have one-density 1/4, while any linear parity prefix is balanced. Any two distinct query monomials are distinguished by assignments to at most four coordinates.

All remaining gates with data inputs compute linear forms in the data at fixed completed query. Every direct derivative product and every final-sum gate is observable on every assignment through its single XOR path. To distinguish these forms, vary one data bit at a time. In each output the successive partial sums use strictly increasing, distinct sets of records. Individual additions to that sum use disjoint nonempty sets. A quadratic coefficient identifies which of the three outputs of a record is being used. No intermediate in its pair chain has that coefficient. Setting all data to zero excludes complements and varying the data at a nonzero coefficient excludes data-independent substitutes.

A product d_s Y_l in the pair chain and each intermediate pair XOR are observable at least whenever Y_u or Y_v is one, with unrestricted database, since either endpoint output propagates the change. The coefficient of each included record on this union is Y_l, distinct from 0 and 1. It differs from Y_l Y_u by taking Y_l=Y_v=1 and Y_u=0, and likewise from Y_l Y_v. It differs from Y_u Y_v at Y_u=Y_v=1, Y_l=0. The only remaining possibility is a different member of that same pair chain. Its set of records is different by the strictly increasing prefix convention and no one-term XOR gate exists. These comparisons use only three free completed bits. Again zero data and arbitrary variation exclude complements and data-independent substitutes.

**Reconstruction.** Treat E and the two replies as the inputs and compare only on attainable executions. On data supported at the target record alone, the three differences at its coordinates are 1 plus the XOR of the two partner bits. They can realize each of the three unit vectors, and all other differences vanish. A guarded summand and every sum prefix are observable everywhere. Any two different sets of summands can be distinguished by choosing a coordinate of their symmetric difference and activating that unit vector on an incident target. No gate adds a one-term prefix. An unguarded difference can agree with a sum on all those tests only for the singleton at its own coordinate. The off-support witness above distinguishes that pair. An individual answer coordinate on such a database is zero or a quadratic function of two freely varying bits, while a sum on a target intersecting its support is a nonzero affine function of three free bits. Zero data excludes complements and variation in the data excludes E wires and constants.

For an unguarded difference at v, restrict to a target containing v. The gate is observable throughout this restriction. With only the target nonzero, the unit vector at v distinguishes it from every other difference and every guarded expression not using that gate. Guarded expressions containing it are descendants. Individual reply coordinates are again zero or quadratic, whereas this difference is nonconstant affine. The same zero-data comparison and free variation complete the test.

Thus the real-size all-wire certificate is analytic except for the exhaustive finite rank checks in costs.py. It does not rely on an extrapolation from a small sample. Separately, sample_scan.py tests all non-descendant wires and both signs within each small circuit on 12,864 valid joint samples (64 per index), with zero unrefuted replacements. That numerical evidence is specific to the small instance. No unresolved findings are known.

## 6. Reproduction and branch coverage

Run python3 -I -B costs.py with the initial JSON inputs in submission.json. The size run gives all five exact coordinates. The small test also runs rank_scan at every listed point. Run python3 -I -B sample_scan.py for the separate small scan.

| Subcircuit | Test |
| --- | --- |
| Membership lists | Every legal rank for every declared list, all flag outputs against T |
| Linear prefixes and reduction | All 512 digit assignments at h=6, e=3 against direct polynomial evaluation, including shared prefixes and reduction |
| Recursive splits, odd and even | All words and flag values at widths 4, 5 and 8, checking the complete decoder and gate count |
| Query, both parity sides, pair grouping, partial last triple and reconstruction | N=201, e=2, h=4, every legal index and all 32768 masks with packed truth columns |

At N=201 the four rank flags directly encode membership by their truth tables. All small circuits use the same builders as the component recipes. Data wiring is the identity. For a fixed test database the whole circuit runs at every index and mask. For each basis record, both answer circuits are separately checked on every transmitted mask against direct derivatives. The reconstruction circuit is then checked against all target and basis-record combinations on every odd completed query paired with its translated even query. XOR symmetry permits that reversed order. Linearity in the data for fixed queries extends these checks to every database. All small gate-count equalities are asserted.

## 7. Relation to prior work

The three-position majority identity is the degree-three specialization of the majority base used in DepirCheaper Complexity v2 submissions 165 and 186. It is also the cubic derivative method associated with Woodruff and Yekhanin. The grouped coordinate layout and one-bit parity omission follow the grouped cubic approach. This construction uses a conic plus its nucleus to give every group a rank-independent digit map, and chooses shared contractions by a two-colouring. The asymptotic phase-code, field-tower and interpolation estimates of the source constructions are unnecessary for these finite claims. The argument uses no theorem dependency.
