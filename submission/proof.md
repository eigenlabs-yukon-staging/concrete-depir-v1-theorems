# Completing the pair cover inside each group

## 1. Claim and index order

We claim only h = 21, b = 37, d = 13, J = 4, block size w = 32,768. Use h groups of b symbols, symbol gb+a for letter a in group g, with numbering from zero. There are m = hb = 777 symbols. A label is any three distinct symbols **except** a triple contained in one group. There are d components, each with one bit per label. The native size is

    n₀ = d (binom(m,3) − h binom(b,3)) = 1,010,335,690.

Use a single pad conversion at 10^9. Put L = binom(h+1,3) and S₀ = bL − binom(h,2) = 56,770. Rank in order of component, letter A, letter F, then an integer x below S₀, last field fastest. Write x = zL + y. Decode y as the colex triple i < j < k among 0 through h, so y = binom(k,3)+binom(j,2)+i.

* If k < h the three group and letter pairs are (i,A), (j,z), (k,F).
* If k = h, put u = floor(b/2) = 18. Use groups (i,i,j) for z < u and (j,j,i) otherwise. The three letters are A, A+1+(z mod u) reduced modulo b, and F.

The final z bucket has only binom(h,3) ranks, exactly the triples with k < h. Hence the first case uses all b letters, while the second uses exactly 2u values of z. For an unordered pair of distinct letters precisely one orientation has forward difference in 1 through u since b is odd. Thus the second case covers every two-group triple once and the first covers every three-group triple once. In particular d b² S₀ = n₀.

Let E be the m-bit indicator of the requested label. Send m independent fair bits Y to the first server and Y XOR E to the second. Retain the physical E wires and the following unsigned component wires in order, using the one-based IDs in costs.py.

    835 863 892 919 947 975 1003 1029 1056 1083 1110 1137 1136

The first logical flag has signed literal −836, the opposite polarity of physical wire 835. Retain 835 itself. At component zero use truth table 4 on (component sum, physical flag), true exactly on (1,0). All other mask gates have table 8, true on (1,1). No NOT gate occurs at a query output, in client state or in reconstruction. Tests for an observable flip of a logical flag are identical for the underlying wire.

For each component form the binary multilinear cubic whose coefficients on the label monomials are the corresponding records. Each server returns the m first partials of each cubic at its query, component then symbol order. In each component XOR corresponding replies, AND with the respective E bits and XOR these products by a running sum in symbol order. Mask these component sums as above, then XOR them in order. A record on symbols i,j,k contributes the cyclic sum of E_i(E_j Y_k + E_k Y_j + E_j E_k) to its component sum. The terms containing Y appear twice, leaving exactly E_i E_j E_k, the label match bit. Reconstruction therefore always returns the requested component's record. Either complete query by itself is uniform independently of the target. Correctness and privacy are perfect. There are no setup hints, shared coins, server coins or adaptive steps. The decoding costs GR = d(3m−1)+2d−1 = 30,315 gates.

## 2. Two kinds of tiles and the exact layout

Partition all unordered pairs of distinct symbols into tiles. A tile is a graph on a specified list of query positions. Its key is the query bits on this list, with the first listed bit least significant. Include the following tiles in order.

1. Use T = b² transverse cliques. In lexicographic order of (u,v) over the prime field modulo b, designate letter u+gv in each group g and take all pairs of the h designated symbols. Two groups have invertible difference, so every cross-group pair occurs exactly once. Use increasing group order for the key.
2. For each group in order partition its b letters consecutively into J bins, giving the first b mod J bins one extra letter. The sizes are 10,9,9,9. For each cyclic successor pair of bins P,Q in order of P, make an augmented tile on P followed by Q, with all edges between P and Q and every edge inside P. For every remaining unordered bin pair in lexicographic order make a plain tile with just the cross edges, smaller bin index first. Order letters increasingly within each bin. This gives B₀ = binom(J,2) = 6 tiles per group. Different bins meet once. Each bin's internal edges occur only at its outgoing successor tile.

For each transverse tile and every output t, sum the records through t and any selected edge avoiding t. If t is designated, delete that symbol itself from the available set. Another letter from its group is allowed. For an inner tile in group g include only output positions t outside g, taking all records through t and a selected edge. A selected edge has both key bits set. The legal labels ensure every computed term exists. Conversely, for any label and any member t of it, the other pair lies in just one tile, which includes the t position. Thus the XOR over tiles for each t gives the derivative exactly.

Store one block per tile and key, in tile then increasing key order. The row begins at offset zero and contains all components in order, with included coordinates in increasing symbol order. A transverse row has dm useful bits and an inner row d(m−b). Both fit one block. Address each tile by its unaltered key wires plus the fixed sum of the preceding tiles' block counts. All keys are possible, and the read ranges are disjoint. Every useful position enters its coordinate chain even when its selected value is zero. Alignment gaps are written zero to keep the next row entirely in its one assigned block. Removing an interior position would straddle the boundary. The final block stops at the last useful bit. There are no address gates. Write x,y for the two bin sizes of an inner tile. Sums over bin pairs below include both kinds once per pair.

    S = (T 2^h + h sum_pairs 2^(x+y) − 1)w + d(m−b)
    R = B = T + h B₀
    U = d(Tm + h B₀(m−b))
    GA = U − dm,   Cq = m,   Ca = dm.

Each coordinate uses a running XOR in tile order over its included positions, so the gate count subtracts one initial term per position.

## 3. Preprocessing and support counts

In all tables a zero sum is constant, a one-record sum is the raw data wire, and every larger computed support is shared. At fixed component and output t, call the parity for a complete graph a clique. On at least three selected symbols XOR the clique dropping the largest with the star from that largest symbol to the others. A star with two or more leaves recursively drops the largest leaf and XORs its edge record back in. With r available symbols these recurrences create H(r) = 2^r − 1 − r − binom(r,2) cliques and equally many nontrivial stars.

A transverse tile has h designated choices of t with h−1 available symbols and m−h others with h. Each nontrivial clique determines t by intersection of its records, then the tile by two of its other symbols. A star determines its two common symbols and the tile from two leaves. Its only duplicate swaps t and the centre when both are designated and the leaves lie below both. Both recurrences then have the same parents. For lesser common group j there are h−1−j greater choices and 2^j−1−j possible leaf sets. This gives the exact number per transverse tile per component

    G = 2[h H(h−1) + (m−h)H(h)] − sum_{j=0}^{h−1} (h−1−j)(2^j−1−j).

For an inner tile fix a component and t outside its group. Write U₁,V₁ for the selected subsets of P,Q. For each j in Q build stars from j to U₁ by dropping the largest leaf. For each U₁ start with the clique on U₁ if augmented and with zero otherwise. Add the stars for V₁ in order by XOR, sharing the recursion that drops the largest j. In a plain tile every nonempty rectangle occurs, and the star itself is the rectangle for a singleton V₁. Thus its count is

    I_plain(x,y) = (2^x−1)(2^y−1) − xy.

In an augmented tile the clique and star circuits within P cost 2H(x). The cross stars cost yA where A = 2^x−1−x. For |U₁| at least two every nonempty V₁ needs one further XOR. For a singleton U₁ just the V₁ of size at least two need another XOR. Therefore

    I_aug(x,y) = 2H(x) + yA + A(2^y−1) + x(2^y−1−y)
    GP = d [ T G + h(m−b) sum_pairs I_kind(x,y) ].

For inner supports each record identifies the repeated group and the external t. Removing t recovers the edge set, hence the unique inner tile. Rectangles with both sides nonempty recover both subsets. Within an augmented tile cross-edge sets identify both subsets whenever nonempty. A standalone cross star for |U₁| at least two has no internal edge while the corresponding augmented row includes these internal edges. Supports confined to P use the ordinary clique and star distinction, with t external so it cannot swap with a bin letter. This proves that all inner counts are disjoint. A transverse support with one common symbol has its remaining edges across groups, while an inner support with one common symbol has them within a group. For two common symbols the transverse leaves are in distinct groups and the inner leaves are in the same group. Thus the two parts have no duplicate gate supports.

## 4. Client compiler and exact count

Use the 30 binary index inputs, low bit first. Extract component, A and F by successive division stages with radices d,b,b. In each stage having domain size n take intervals of width n/radix. The residual after these stages is x of section 1. A final arithmetic stage divides x using b buckets of width L with the last shortened as specified, then decodes y by colex.

1. Put r equal to the specified interval width. Form comparisons at jr for j from 0 to radix inclusive with end comparisons true and false. For a positive internal threshold start with the input bit at its least significant set position. Visit higher positions in increasing order, AND for a set threshold bit and OR otherwise. At each step the result tests the comparison of the processed low bits. AND each comparison with the negation of the next to get digit flags.
2. For each low bit needed for r possible remainders OR the flags whose interval start has that bit set, in adjacent pairs by rounds carrying odd tails. Subtract this number from the input modulo the retained width. For bits a,b and borrow z output (a XOR b) XOR z and propagate ((NOT a) AND b) OR ((NOT (a XOR b)) AND z). Exactly the selected interval start is subtracted, giving the residual in [0,r). Keep the flags, pass the residual to the next stage and replace n by r.
3. Decode the final group rank in the final arithmetic stage. For degree p = 3,2,1 form intervals with starts binom(j,p) for j from p−1 through h+p−3. Use the same comparison, interval and residual method with a false comparison at the final exclusive upper bound. Keep flags in each degree and omit the final subtraction. Consecutive starts differ by binom(j,p−1), proving the colex decoding.

With the x stage's decoded flags I,J₁,K for i,j,k and Z for z, let B₁ = K[h], left = B₁ AND OR(Z[0..u−1]), right = B₁ AND NOT left. Use zero for impossible positions. For each group g below h build three role flags

    G0 = (I[g] AND NOT right) OR (J₁[g] AND right)
    G1 = (J₁[g] AND NOT left) OR (I[g] AND left)
    G2 = K[g] OR (I[g] AND right) OR (J₁[g] AND left).

These realize exactly the three group orders in section 1. Also emit direct[v] = Z[v] AND NOT B₁ for v below b and delta[j] = B₁ AND (Z[j−1] OR Z[j−1+u]) for 1 ≤ j ≤ u. The OR over a list uses adjacent-pair rounds carrying odd tails. The output order is role-major flags in group order, then direct and delta in increasing order.

Each arithmetic stage uses a reduced ordered decision diagram (highest variable first, complemented edges, low child normalized nonnegative, equal children collapsed, identical nodes interned). Mask every stage input bit with validity, mapping invalid inputs to zero. The diagram is a compile-time truth representation. The recursive gate operation takes the highest variable, applies the truth table on the two cofactors and interns the result. Induction on that variable establishes exact equality testing. Intern equal functions up to sign in order of generation, including constants and inputs. Absorb signs by permuting gate tables.

In direct-consumer rounds visit live nonterminal gates in increasing order, skipping those with an unconditionally sensitive consumer. Try constant zero, then the two operands, each positive then negative, keeping the first choice preserving every immediate consumer's diagram. Apply compatible edits in order, excluding already edited gates and consumers as in substitute. The retained gate functions are checked again. Emit reachable gates by output-order depth-first traversal visiting left before right. In each further round listed in fixes use local IDs (inputs first, starting at one) in the stage with the named input count. Redirect each specified gate to its listed wire, recursively copying from outputs and omitting unreachable nodes. After every edit compare every signed stage output diagram against the original on the entire stage domain. The rows naming domain 130 apply to the small test alone. Diagram calculations, pruning and equivalence checks are offline.

To make middle-letter indicator M[v] start with direct[v] and XOR in delta[j] AND [A = v−j mod b] for j = 1 through u in order. At most one of these terms is active. For every group and letter AND each role's group flag with its corresponding letter flag (A, M, F in that order) and XOR the three products left to right. The roles always give distinct symbols, even when two groups coincide. The result is E. XOR every E bit with its corresponding coin for the second message. The cost script counts one gate per reachable binary table, obtaining GQ = 9,723 including all 777 coin XORs. All retained E wires are physical positive outputs.

## 5. Full-size irredundancy

The finite certificate scan in costs.py generates 81,517 legal ranks by deterministic sampling including arithmetic boundary perturbations and every final x value with legal higher digits. Evaluate the circuit through E and the physical component outputs, with coins tied to zero. For each counted gate g in this part, flip its value and recompute all descendants topologically. Record the lanes where an output changes. A harmless non-descendant replacement must agree with g on every such lane since a differing bit is exactly the flip. Intersect these tests over batches, permitting both polarities, every independent wire and both constants. The assertion requires zero survivors, which holds at all 8,946 gates before the final coin XORs. These finite counterexamples suffice to exclude substitutions. The arithmetic argument and diagram checks prove correctness on all ranks.

For the remaining comparisons, the coins occur only in the final 777 XORs, one independent coin per coordinate. The code checks that wiring. For any earlier gate there is an observable rank, and all coins are free at this rank since flipping the gate changes the same state or second message positions for every coin vector. A coin or coin XOR candidate can be varied independently there. For a final gate itself, varying its coin separates it from every wire except that same coin or its complement, and its E bit takes both values by choice of target. Hence all 9,723 gates are covered.
**Lemma R+ (all wires of reconstruction, honest executions, emitted parameters).** Fix the component c
of the target and let A range over all target labels. Write E for its indicator. In component c put
D_t = A1_t ⊕ A2_t for the two answer bits' difference and G_t = E_t D_t. Every G and every
coordinate-chain gate is observed at the final output on this entire domain: there is just one path through
XORs and the true component mask. D_t is observed on the subdomain t in A. Distinguishing a candidate
on the stated observation domain suffices even when the candidate is an ancestor, since it is unchanged.
All data wires vanish at database zero, disposing of complements of data wires. Data-independent wires
(and their complements) cannot match a function that varies with the database at a fixed index and coins.
Other components' data are independent.

For nonempty coordinate set Z put H_Z = XOR of G_t for t in Z. This covers singletons G_t and all prefixes.
At Y = 0 on the database with just record (c,A) set, H_Z is the parity of |Z intersect A|. These signatures
are injective, including the empty set: if a bit vector sums to zero on all legal triples, restrict to triples of distinct groups. Comparison of
triples with two fixed groups shows that every group is constant, comparison with two common groups shows
all groups have the same constant, and three copies force it to zero. Thus every H_Z is nonzero and differs
from every other such wire. Each answer input has a quadratic term in Y on a single record containing
its coordinate, whereas D and H have degree at most one (the same quadratic cancels in D). D_j differs
from every H_Z: take A avoiding j and a record {j,i,k} with just i in A, choosing k outside A. D_j = Y_k
and all G vanish on this database. With c selected, any component-output sum containing c descends from
the H gate being tested, and any such sum excluding c is zero.

For D_t on t in A, a singleton target record gives 1 at Y = 0 and the zero database gives 0.
D_j for j different from t is distinguished by choosing A containing t but avoiding j and using that
same singleton target record. Any non-descendant H_Z omits t. Choose the other two symbols of A in
distinct groups other than t's, with equal Z membership (at least three groups are available). On the
singleton target at Y = 0 the H value is zero. The quadratic distinction from answer inputs still applies.
Finally the component masks and their output XOR prefixes are observed on all executions. A nonempty
set of components yields the target bit exactly when the selected component is in the set, and zero
otherwise. Different sets thus differ, and no earlier data wire can equal such a function: earlier wires
ignore the component choice when the label, database and Y are held fixed. For the full set one can
vary the target component bit independently of any earlier wire's single data component (d ≥ 2).
This exhausts the reconstruction circuit, including its inputs.

**All wires in setup.** Section 3 proves distinct nontrivial linear supports. A single database basis vector separates unequal supports and zero excludes complements. Every clique or completed row gate drives a stored position, including cliques within P by taking the other side empty. A clique's internal star feeds the row on the centre and exactly those leaves with coefficient one. The other summand of this row uses only leaf edges. A cross star in an augmented table feeds the row with the same first subset and its own singleton second subset. That row's other summand is confined to P and independent of this cross star. These observations also cover the smaller stars reused to build larger ones. Hence any single-gate change can be observed at a stored output.

**All answer wires.** For any component and t, every data wire of its answer computation is the XOR for a nonempty set of contributing tiles (a read position or a fold prefix). Its multilinear terms in the database and query have form x_{c,{t,i,j}} q_i q_j. Every such tile contributes at least one pair, and the term recovers the component, output symbol and tile by the unique pair location. Distinct wires therefore have distinct nonzero polynomials. One can isolate a distinguishing term with a single record and just two query bits set. Zero data exclude complements of data wires and varying data exclude query-only or constant substitutes. Flipping any such wire reaches the answer by an unconditional XOR path. In particular no whole read can be removed by assigning its positions other available wires. Each position has a separate path to a different answer coordinate, and its distinguishing coefficient is unavailable at any other independent wire. There are no duplicate reads, ignored useful positions or duplicate answer bits. Every query bit affects a derivative on some basis record and query positions are jointly uniform. Every reply position is used on some target containing its symbol in its component.

## 6. Checks and provenance

The compiler is tested at h = 5, b = 7, d = 3, including both the ordinary and repeated-group branches and the explicit rewrites. It enumerates every valid rank against a separate list of sorted triples that is checked for uniqueness and size. Each coin occurs only in its own final XOR, checked structurally. Evaluating both common coin values therefore covers all vectors coordinatewise. The server costs are closed forms. Further tests expand every row of a 4 by 3 bin pair in both kinds of inner table as edge supports and check the gate counts. At h = 4, b = 5, d = 3 the code checks all pair locations and compares tiled derivatives on all basis databases at fifteen masks. It also checks decoding on a sample of targets. These tests are outside the theorem's domain.

This uses the Woodruff–Yekhanin cubic derivative identity and develops our team's prime-field packing construction (Yukon 7761e11f-dc8f-4d87-94cf-de0116ab55b8). The new pair partition admits two-group labels, changes which terms are eligible at the transverse tables and gives a cyclic orientation decoder. All proofs and costs are supplied here. No result from another submission is assumed.
