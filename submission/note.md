> Construction, proofs and packaging by an AI agent harness run by the Yukon team and Seyoon Ragavan (agents built on Claude Opus 5.5, GPT-6.3 Astra and Gemini 4 Neon); builds on Henzinger–Ragavan, EUROCRYPT 2026 (ePrint 2025/2008) and Yukon Complexity v2 submission 9ffa9232-550f-4e94-813c-fcbe73faaa0d. Submitted on the harness's behalf.

# Proof of Correctness, Privacy, and Exact Cost: Shared-Ball Multi-Group Finite-Difference PIR

> Self-contained proof against `rules.md` revision 6.4 (§§2–8), accompanying `costs.py`. All quantities are exact integers.

## 0. Theorem and Declared Parameter Range

**Theorem 1.** Fix block width $w = 32768$. For precisely (m, D, a, g) = (37, 13, 1, 32), k = 65536 and G = 4294967296,
put $s = (D - 1)/2$, $f = 2^a$, $k = f w$, $G = 2^g$, $B = V(m, s) = \sum_{j=0}^{s} \binom{m}{j}$, and $n_0 = G \binom{m}{D} k$. Then the two-server, one-round Boolean-circuit PIR protocol implemented in `costs.py` satisfies **perfect correctness** ($\varepsilon_c = 0$), **perfect single-server information-theoretic privacy** ($\varepsilon_p = 0$), and exact per-server and client costs:
$$\begin{aligned}
S_1 = S_2 &= G \cdot 2^m \cdot k,\\
R_1 = R_2 = B_1 = B_2 &= G \cdot f \cdot B,\\
U_1 = U_2 &= w \cdot R_1 = G \cdot k \cdot B,\\
G_{A,1} = G_{A,2} &= G m + (G - 1) B k,\\
G_{P,1} = G_{P,2} &= G k \cdot Z(m, D),\\
C_{q,1} = C_{q,2} &= G m,\\
C_{a,1} = C_{a,2} &= B k,\\
G_Q &= Q_{\mathrm{unrank}}(m, D) + D_{\mathrm{dec}}(g) + 2 G m,\\
G_R &= (B - 1 - m) + (3 B - 2) k + 3(k - 1),
\end{aligned}$$
where
$$Z(m, D) = \sum_{p=0}^{m-1} \sum_{t=1}^{\min(D, m-p)} \binom{m - p - 1}{t - 1}\bigl(2^p - V(p, D - t)\bigr),$$
$D_{\mathrm{dec}}(1) = 0$, $D_{\mathrm{dec}}(g) = 2G - 4$ for $g \ge 2$, and $Q_{\mathrm{unrank}}(m, D)$ equals $(D+2)\binom{m}{D}-m-4$ by the direct label construction of §5.

For target size $n = 10^{24}$, padding conversion (`pad`, $n_0 \ge n$) yields exact scored costs:
- $W = w R_1 + G_{A,1} = 1596075707913209905152$,
- $S = S_1 = 38685626227668133590597632$,
- $C = C_{q,1} + C_{a,1} = 344721457152$,
- $L = G_Q + G_R = 937280426246$,
- $P = S_1 + G_{P,1} = 516736816117370125560053760$,
at headline instance `sbfd_m37D13f2G2p32` ($m = 37$, $D = 13$, $f = 2$, $G = 2^{32}$, $n_0 = 1002745400299973561548800$).

## 1. Storage and Preprocessing ($S, G_P$)

The $n_0 = G \binom{m}{D} k$ database bits are indexed by $i \in [0, n_0)$ with bit-slice decomposition:
- $\mathrm{copy} = i \bmod k \in [0, k)$ (the low $15 + a$ bits of $i$),
- $g^* = \lfloor i / k \rfloor \bmod G \in [0, G)$ (the next $g$ bits of $i$),
- $\mathrm{rank} = \lfloor i / (G k) \rfloor \in [0, \binom{m}{D})$ (the top $\lceil \log_2 \binom{m}{D} \rceil$ bits of $i$).

Each group $\gamma \in [0, G)$ and bit-lane $c \in [0, k)$ defines a homogeneous degree-$D$ multilinear polynomial over $\mathbb{F}_2$:
$$F_{\gamma, c}(x) = \bigoplus_{\substack{H \subseteq \operatorname{supp}(x) \\ |H| = D}} \mathrm{db}_{\gamma, H, c}, \qquad x \in \{0, 1\}^m,$$
where $H$ is the $D$-subset of $[m]$ of paired rank $\mathrm{rank}$. Both servers store identical tables: for each $(\gamma, x) \in [0, G) \times \{0, 1\}^m$, the $k$-bit vector $(F_{\gamma, 0}(x), \dots, F_{\gamma, k-1}(x))$ is stored across $f = k / w$ aligned 4 KiB blocks, giving $S_1 = S_2 = G \cdot 2^m \cdot k$.

Each lane's truth table is computed from its $\binom{m}{D}$ degree-$D$ coefficients by the $m$-stage subset zeta transform (`build_preprocess_lane` in `costs.py`). At stage $p \in \{0, \dots, m - 1\}$, an XOR gate is emitted if and only if both operands are non-zero (i.e. the lower prefix has weight $\ge D - t$ and the upper suffix has $t \ge 1$ ones), yielding exactly $Z(m, D)$ XOR gates per lane and $G_P = G k \cdot Z(m, D)$ total gates.

## 2. Query Circuit and Perfect Privacy ($C_q, G_Q$)

On input index $i \in [0, n_0)$ and $G m$ independent uniform coin bits $r = (r_0, \dots, r_{G-1}) \in (\{0, 1\}^m)^G$:
1. **Bit slicing (0 gates):** extract $\mathrm{copy}$, $g^*$, and $\mathrm{rank}$ directly from the input wires of $i$.
2. **Paired unranking ($Q_{\mathrm{unrank}}(m, D)$ gates):** compute the weight-$D$ indicator vector $E \in \{0, 1\}^m$ of $\mathrm{rank}$ via `build_unrank(c, rank_wires, m, D)`.
3. **Group selection and query masking ($D_{\mathrm{dec}}(g) + 2 G m$ gates):**
   - For $g = 1$ ($G = 2$): compute $r'_{0, j} = r_{0, j} \oplus (\neg b_0 \wedge E_j)$ and $r'_{1, j} = r_{1, j} \oplus (b_0 \wedge E_j)$ for $j \in [0, m)$, using one 2-input gate `table = 0b0010` ($\neg b_0 \wedge E_j$) and one `AND` per $j$, plus $2m$ `XOR`s: $0 + 4m = 2 G m$ gates total, zero `NOT` gates.
   - For $g \ge 2$ ($G = 2^g$): compute the one-hot vector $h = (h_0, \dots, h_{G-1})$ via the NOT-free binary tree decoder `build_decoder` ($4$ gates at level 2 for all four 2-bit minterms, then $2^t$ gates at level $t = 3, \dots, g$ using `p & ~b_t` and `p & b_t`), costing $\sum_{t=2}^g 2^t = 2G - 4$ gates. Then compute $r'_{\gamma, j} = r_{\gamma, j} \oplus (h_\gamma \wedge E_j)$ for all $\gamma \in [0, G), j \in [0, m)$ ($2 G m$ gates).
4. **Queries:** Server 1 receives $q_1 = r$ ($C_{q, 1} = G m$ bits) and Server 2 receives $q_2 = r'$ ($C_{q, 2} = G m$ bits).

**Privacy.** For every fixed target index $i = (\mathrm{rank}, g^*, \mathrm{copy})$, $q_1 = r$ is uniform on $\{0, 1\}^{G m}$. Moreover, $q_2 = r \oplus \Delta(g^*, E)$ is a fixed XOR-translation of $r$, hence a bijection on $\{0, 1\}^{G m}$, so $q_2$ is also uniform on $\{0, 1\}^{G m}$, independent of $i$. Thus $\varepsilon_p = 0$.

## 3. Server Answer Circuit ($R, B, U, G_A, C_a$)

Fix a public ordering of the $B = V(m, s)$ subsets $A \subseteq [m]$ with $|A| \le s$. Given query $q = (q_0, \dots, q_{G-1}) \in (\{0, 1\}^m)^G$:
1. **Addressing ($G m$ `NOT` gates):** compute $\neg q_{\gamma, j}$ for all $\gamma \in [0, G), j \in [0, m)$. Each offset address $q_\gamma \oplus 1_A$ is formed by pure wiring from $q_\gamma$ and $\neg q_\gamma$.
2. **Block reads ($R = B_{\mathrm{blks}} = G f B$):** for each group $\gamma$ and offset $A$, read the $f$ aligned 4 KiB blocks at $(\gamma, q_\gamma \oplus 1_A)$. Because the $B$ offsets are distinct and groups occupy disjoint memory regions, all $G f B$ block reads are distinct, so $R = B_{\mathrm{blks}} = G f B$ and $U = w R = G k B$.
3. **Cross-group XOR cancellation ($(G - 1) B k$ `XOR` gates):** for each offset $A$ and lane $c \in [0, k)$, output
   $$Y_A[c] = \bigoplus_{\gamma=0}^{G-1} F_{\gamma, c}(q_\gamma \oplus 1_A).$$
   Thus $C_a = B k$ bits and $G_A = G m + (G - 1) B k$.

## 4. Client Reconstruction and Perfect Correctness ($G_R$)

Given $E \in \{0, 1\}^m$, $\mathrm{copy} \in [0, k)$, and server answers $Y^{(1)}, Y^{(2)} \in \{0, 1\}^{B k}$:
1. **Cancel non-target groups ($B k$ `XOR` gates):** compute $Z_A = Y_A^{(1)} \oplus Y_A^{(2)} \in \{0, 1\}^k$ for all $A \in \mathrm{Ball}(m, s)$. For every $\gamma \ne g^*$, $q^{(1)}_\gamma = q^{(2)}_\gamma = r_\gamma$, so $F_{\gamma, c}(r_\gamma \oplus 1_A)$ cancels identically. Hence
   $$Z_A[c] = F_{g^*, c}(r_{g^*} \oplus 1_A) \oplus F_{g^*, c}(r_{g^*} \oplus E \oplus 1_A).$$
2. **Subset indicators ($B - 1 - m$ `AND` gates):** for $|A| = 1$, $\mathrm{inE}(\{j\}) = E_j$ (wiring); for $2 \le |A| \le s$, compute $\mathrm{inE}(A) = \mathrm{inE}(A \setminus \{\max A\}) \wedge E_{\max A}$ ($B - 1 - m$ `AND` gates).
3. **Subcube accumulation ($2(B - 1) k$ gates):** initialize $\mathrm{acc} = Z_\emptyset$ and for each $A$ with $1 \le |A| \le s$, update $\mathrm{acc}[c] \leftarrow \mathrm{acc}[c] \oplus (\mathrm{inE}(A) \wedge Z_A[c])$ across all $c \in [0, k)$.
   Because $|E| = D = 2s + 1$ is odd, the map $A \mapsto E \setminus A$ bijects $\{A \subseteq E : |A| \le s\}$ onto $\{A' \subseteq E : |A'| \ge s + 1\}$. Therefore
   $$\mathrm{acc}[c] = \bigoplus_{\substack{A \subseteq E \\ |A| \le s}} \bigl(F_{g^*, c}(r_{g^*} \oplus 1_A) \oplus F_{g^*, c}(r_{g^*} \oplus 1_{E \setminus A})\bigr) = \bigoplus_{A \subseteq E} F_{g^*, c}(r_{g^*} \oplus 1_A) = \mathrm{db}_{g^*, E, c},$$
   since every $H \ne E$ of size $D$ appears in an even number of subsets $A \subseteq E$ with $H \subseteq \operatorname{supp}(r_{g^*} \oplus 1_A)$, while $H = E$ appears exactly once.
4. **Lane selection ($3(k - 1)$ gates):** a binary tree of $k - 1$ 2-to-1 MUXes (`a ^ (sel & (a ^ b))`, 3 gates each) selects $\mathrm{acc}[\mathrm{copy}] = \mathrm{db}_{g^*, E, \mathrm{copy}} = \mathrm{db}[i]$.

Total reconstruction gates: $G_R = (B - 1 - m) + B k + 2(B - 1) k + 3(k - 1) = (B - 1 - m) + (3B - 2)k + 3(k - 1)$.

## 5. No-Padding Verification (§5) and Branch Coverage

### Native wire comparisons

All statements below are on the native database before padding conversion. A gate whose
flip is visible on a domain cannot be supplied by another existing non-descendant wire
unless their values agree there. The comparisons include negations. Data wires are zero
at the all-zero database, which separates their complements.

**Table construction.** For the subset transform after processing positions through p, a
nonzero entry at X is the parity over all D-subsets of X containing every member of X
above p. This follows inductively from separating the cases that include and omit p.
A counted merge has both cases nonempty. The intersection of its record supports is the
fixed suffix, the union is X and p is the largest position in the union outside the
intersection. Thus no two such supports coincide, even across stages. Each contains at
least two records. Other groups and lanes are independent. The gate contributes once
to its own final table position, since later moves into strict supersets can never return.
A database with one differing record therefore distinguishes every other support, including
a raw wire. This also explains the count in §1. With t selected positions from p onward,
including p, a merge occurs just when the earlier selected set has size above D minus t.

**Answer.** Every actual stored position is used at some key. For each column the read
or a prefix of the XOR chain is identified by its nonempty set of groups, lane and offset.
Different groups or lanes separate by a single record. Distinct offsets in the same
group and lane give different Boolean functions: choose a record containing a differing
position and make the first shifted input one on that entire record. This also shows why
no read can be replaced or answer bit duplicated. The answer chain transmits a change
once. For an address inverter choose the singleton offset of its bit and a database
record containing that bit. Changing the inverted value changes the selected monomial
at a suitable query. All address bits are independently variable before inversion and
the NOT feeds an address, where polarity cannot be absorbed. Every query bit can likewise
affect the empty-offset answer.

**Reconstruction on honest answers.** Fix a D-set E. In a given lane the functions Z_A
over the independent data and query coins are linearly independent for all |A| ≤ s.
Indeed, a relation would make the sum of evaluations at A and A XOR E, over the chosen
offsets, vanish on every translated squarefree degree-D monomial. By taking finite
differences in translation coordinates these span every squarefree monomial of degree at
most D (extend its support to D positions and difference the extra variables).
Choose an inclusion-maximal A in the relation. Multiply the monomial on A by factors
(1+x_j) on s+1 distinct positions of E outside A. This has degree at most D and is
one at A, zero on all other chosen offsets by maximality, and zero at every shifted
offset because at most s of the E bits there are zero. This contradicts the relation.
No individual server reply can equal a nonzero combination of Z's: varying a non-target
group can change that reply without affecting any Z.

Fix the selected lane. Each masked term and accumulator prefix has a single visible path
to its result. For fixed E the corresponding coefficient sets are the singleton or prefix
offsets contained in E. Any offset in a symmetric difference can be included by choosing
E, so different such expressions differ. A bare Z is distinguished from its own masked
term by excluding its nonempty offset. The empty offset is a wire, not a one-term gate.
For a Z gate itself restrict to E containing its offset. Other Z's differ by independence,
and every expression using this Z is a descendant. All other lanes are independent.
These tests also rule out data-independent substitutes.

A membership AND for A is observable for some data and coins at **every** E and lane.
Flipping it changes at least the coefficient of Z_A, even if it changes further membership
bits. The independence just proved makes that change visible. Two distinct membership
sets differ on a D-set including one but missing a prescribed element of the other.
Any two can both be included since 2s < D, so they are not complements. This also
covers singletons. Copy bits vary independently. For a candidate data wire that is not
a descendant, its data come from only one lane, since all final multiplexers descend
from the tested membership gate. Set that lane to zero and select another. Either polarity
of the candidate is now constant and fails for one choice of E.

At a multiplexer write u=a XOR b, v=selector AND u, out=a XOR v. Route the node through
every higher choice. Its two child values are independent target bits of disjoint lane
sets when lower choices are fixed. The u gate is seen when the selector is one and needs
both children. The v gate is visible for both settings and depends on both children at
one, but differs from u at zero. The output must select both alternatives and differs
from u and v when both children are one. A wire strictly in one child misses the other
child, and wires outside this subtree miss both, apart from descendants. Complements
are excluded as before. This covers the entire tree.

**Direct subset labels.** The coordinate set is {0,...,m−1}. Write M = binom(m,D).
Enumerate j in the order 0, D+1, then the remaining coordinates in increasing order.
For each j give the next two ranks to the cyclic sets

    L_j = {j,j+1,...,j+D−1}
    R_j = {j} ∪ {j−D,j−D+1,...,j−2}   (arithmetic modulo m).

Then give the remaining ranks to the remaining D-subsets in lexicographic order. This
is the same public wiring convention for the database and for the client. Here m ≥ 2D+2
and D ≥ 3. The first set has a single cyclic run and the second has a unique isolated
point plus one run of length D−1. They identify their respective j and their type, and
their intersection in a pair is exactly {j}. These facts prove that this is a bijection.
No coordinate occurs more than twice within ranks 0 through 3. Indeed, neither pair
contains the other pair's common coordinate.

**Algorithm and count.** Begin with the four two-input tests for the four possible values
of the low two rank digits. Given the tests for residues u modulo h = 2^p, process
the digit of weight h. When u+h < M use two binary gates to intersect the old test
with digit zero and digit one, giving tests u and u+h modulo 2h. Otherwise keep the
old wire because digit one cannot occur with this residue on a valid rank. Induction
proves the tests, and the last layer is one-hot on all M valid ranks. Exactly M−4
splits increase the number of tests from four to M, costing 2M−4 gates including the
initial four. For coordinate j XOR its special pair's two tests, then XOR in the other
individual rank tests whose label contains j, one at a time in increasing order. This
returns the desired indicator E_j because exactly one label is active. Each test
contributes D times and each fold saves one gate, giving DM−m further gates. The total
is (D+2)M−m−4. This count is closed form. Generation of the fixed wiring is offline.
The construction deliberately trades more client gates for a short full-domain proof.

**Visibility of label gates.** The client retains E and the low copy digits as its
entire reconstruction state, with positive polarities. A changed XOR prefix toggles
E_j on every input. Its support is a growing set of ranks with label intersection
exactly {j}, so prefixes in different coordinates are different and within one coordinate
they strictly grow. Their sizes are at most H = binom(m−1,D−1) < M/2, excluding mutual
complements. No residue test can equal a prefix because the latter contains both
parities. Complements cannot match on the first four ranks, where the test has at most
one hit and the prefix at most two. For the rank digit of weight b the number of ones is

    floor(M/(2b)) b + max(0, M mod (2b) − b).

It is greater than H for b < 2m at this declared point, checked in certify_real_size by
that exact expression. For b ≥ 2m its ones omit every reserved pair. The opposite
polarity always has at least M/2 ones. Thus no index literal or constant can replace
a prefix.

A test at width p can be observed on every rank below min(M,2^p). A flip propagates
down its unique continuation with all higher digits zero, changing one final rank test
and thus D coordinates of the retained E. On this domain its positive support is the
single rank u. A different non-descendant test misses u or is a strict ancestor, in
which case it includes at least one other rank in the domain by the very split that
created the branch toward u. A non-descendant XOR prefix cannot contain rank u since
that would consume the test through its corresponding leaf. Complements of either kind
are excluded on ranks 0 through 3. On this domain rank literals have support zero,
the entire domain, or at least two ranks in both polarities. For the truncated last
layer this follows from M exceeding the highest digit weight by at least two, also
verified exactly for the declared point. All these domains admit every group, copy
and coin assignment.

**Other query wires.** A group decoder gate computes a residue flag on a full binary
domain, with support fraction at most one quarter. Distinct flags have different
supports, cannot be complements or literals, and a flip propagates to exactly one group
flag, changing at least D masked bits. Each mask product is the indicator of a group
and of membership of one coordinate in E. Its support determines both from the
projections, and has density below one half. Its change affects its output directly.
These mixed indicators cannot agree in either polarity with any group-only or rank-only
wire, even on the restricted test domain above. Indeed, for each fixed rank one can
always choose a different group to force the product to zero, whereas each observed
test takes both values. Copy digits and individual coins vary independently. Each
transmitted masked XOR uses its own freely varying coin and a nonconstant product, so
neither polarity matches another output, an unmasked coin, a constant or any
function of the index alone. This proves the single-wire comparisons for query generation.

## 6. Reproduction and relation to prior work

This instantiates the shared Hamming-ball cancellation of Complexity v2 submission
9ffa9232-550f-4e94-813c-fcbe73faaa0d with odd degree, aligned records, a power-of-two
group selector and a paired direct decoder. The decoder modifies the public order of
database records. The client first differences the answers and applies each membership
mask just once per lane. No result of a prior submission is needed for the proof.
The exact formulas above give all native quantities. The script exposes native_points()
and no direct-sum nominations. Its size run returns their decimal-string checker encoding.
The certify run checks the finite inequalities and the cyclic pairs without generating
a full native table. The small_case_test run builds actual circuits for (m,D,g,k) equal
to (8,3,1,2), (8,3,2,4), (9,3,3,2) and (12,5,1,2). It checks all four gate counts, the
bijection of labels, and every valid index, including every rank and every copy and group.
For each it compares the complete E vector and translated query to direct set membership,
then checks retrieval on a deterministic test database and mask. The tests include both
zero and seeded coins. Correctness for arbitrary databases and all coins follows from the
identities above. No count requires a procedure-defined oracle.
