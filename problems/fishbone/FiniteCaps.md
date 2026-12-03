# Finite top extensions of forward chain blocks

## Audit of the core theorem

Let \(Q\) be a countable finite-width poset partitioned into nonempty chains
\(L_i\) without greatest elements. The index order is linear, and all
comparisons across distinct blocks point forward. The discrete and dense
composition proofs give a chain \(C\) with two useful additional properties.

1. Each \(C_i=C\cap L_i\) is empty or a final segment of \(L_i\).
2. For every \(y\in L_k\setminus C\), infinitely many incomparable points
   of \(C\) lie in blocks with index strictly less than \(k\).

To obtain both statements, add them to the requirements on the *selected
chain* in the regional invariant, with (2) quantified over omitted points
of the input upper set \(V\). The finite list of cofinal comparison chains
needs no added requirements. Here are the boundary checks for this induction.

* On a single block select \(V\), a final segment. In integer composition a
  nonempty local input is an upper subset of its region. No selected chain
  is cut after it is chosen. If a point fails the incoming bound, a final
  segment of the actual chain at the earlier origin witnesses (2).
* The discrete list of possible terminal origins is bounded **before** one
  chooses \(V\). If a later point anywhere in the region bounded the terminal
  comparison chain, it would bound a point already in \(V\), hence be in
  \(V\) and cause a new selection. Thus terminal survival is a condition on
  the whole region. At a first region the incoming state is empty and the
  local input is the full intersection of that region with \(V\). A final region either
  changes the state using its own upper subset or keeps the earlier witness.
* On a homogeneous open interval, an arbitrary upper set can first meet a
  region in a proper upper subset. Treat that whole subset locally first.
  A color cofinal on its selected chain then guarantees that the later
  maximal-class selections are above the entire initial chain.
* With no first occupied region, a color is coinitial on the occupied indices.
  Their support need not be convex. If \(t<s\) are occupied, maximal-class
  points at every intermediate index where they occur are in \(V\), by a
  coinitial-color point before that index. Thus the dense construction gives
  actual earlier witnesses for an omitted point of a different class. For
  an omitted point in the selected class, use the strengthened local property.
  The local input is upper even inside a single region, because a same-region
  comparison implies the corresponding color arrow.
* The output list on an endpoint-free homogeneous interval consists of its
  cofinal cover colors and is independent of \(V\). For a convex restriction
  which takes only part of its first or last quotient class, use that class's
  hereditary property on the retained piece. Remove such endpoint classes
  before applying the cofinal-color argument. The residual, when nonempty,
  is an endpoint-free open interval. Finite composition rejoins the pieces.
  Countable exhaustion of a hereditary equivalence class also uses only
  index intervals and never splits an original block.

These checks preserve both strengthened properties for the whole index.
[Dense proof](DenseBlockIndices.md) · [Discrete proof](ScatteredBlockIndices.md)

## Finitely many exceptional points in total

Suppose a countable poset \(P\) has a finite subset \(F\) such that
\(P\setminus F\) has a chain \(C\) with infinitely many incomparable
representatives for each outside point. This applies in particular when
deleting finitely many exceptional tops leaves the core theorem's hypotheses.
Write \(N_C(x)=\{c\in C:c\parallel x\}\), with \(\parallel\) strict
incomparability, and define
\[
F_0=\{x\in F:|N_C(x)|<\infty\},\qquad
H=\bigcup_{x\in F_0}N_C(x).
\]
Only the finite induced poset \(D=F_0\cup H\) needs correction. Choose a
longest chain \(K\) in \(D\). Partition \(D\) by height from below. There
are \(|K|\) antichain levels, each meeting \(K\) once. Then
\(C'=(C\setminus H)\cup K\) is a chain, because all points of \(C\setminus H\)
are comparable with every member of \(D\). Use the levels as parts and the
points of \(C\setminus H\) as singletons. For every remaining point infinitely
many of those singletons are incomparable with it. Assign a fresh one at each
step of a countable enumeration.

This gives a spine. Moreover \(|K|\ge |H|\), so at most \(|F_0|\) points
outside \(C'\) can have only finitely many incomparable representatives on
\(C'\). The claim covers arbitrary finite insertions.

Even one exceptional top can force a finite part. Take \(A=\omega+1\) and
\(B=\omega\), with all of \(A\) below all of \(B\) except for
\(\max A\parallel\min B\). Each of these two points has incomparability
degree one, so no chain gives infinite witnesses to every outside point.
The exceptional pair and all remaining singletons give a spinal partition.

## Infinitely many blocks with finite caps

Let each block now be \(L_i+E_i\), with \(L_i\) nonempty and without a
greatest element and \(E_i\) a finite chain, possibly empty. Use the
strengthened chain \(C\) on the union of the cores \(L_i\). A cap point
is called low here if it has only finitely many neighbors in \(C\).
Put \(S=\{i:C_i\ne\varnothing\}\). Group low caps at index \(i\) by the
initial segment \(G(i)=\{s\in S:s\le i\}\) of the selected block indices.
Write \(E_G\) for one such group.

**Finite-group criterion.** If every \(E_G\) is finite, then \(P\) has a spine.

In fact a low cap \(u\) at \(i\) dominates every \(C_s\) with \(s\le i\).
For \(s<i\), a single failure would make an infinite final segment of \(C_s\)
incomparable with \(u\). For \(s=i\) this follows from the block order.
For each \(s>i\), some point of \(C_s\), when nonempty, is above \(u\).
Consequently \(N_C(u)\) can meet only the first selected block strictly
after \(i\), if one exists. An intervening selected block would place an
intermediate point between \(u\) and every point of the later selected block.
Two caps in different groups are comparable: if \(G(i)\subsetneq G(j)\),
use a selected block in \(G(j)\setminus G(i)\) to put a point strictly
between the caps.

For each finite group form the finite patch
\[
D_G=E_G\ \cup\ \bigcup_{u\in E_G}N_C(u).
\]
Different patches are disjoint. A selected block \(C_s\) can supply neighbors
only to the group with past \(S_{<s}\). All cross-patch pairs are comparable.
On each patch use the finite longest-chain and level construction. Add the
unused points of \(C\) as singletons. The local chains together form a
chain meeting every part of \(T=C\cup\bigcup_G E_G\).

Every remaining \(y\in P\setminus T\) has infinitely many incomparable
points in \(C\). Infinitely many of the parts just constructed are wholly
incomparable with \(y\). To prove this, select a \(c_i\in C\) incomparable
with \(y\) from each of infinitely many distinct parts. If infinitely many
of those parts were mixed, take \(z_i\) in part \(i\) comparable to \(y\),
and pass to one orientation, say \(z_i<y\). All points of \(T\) have finite
incomparability degree within \(T\), by the finite patches. Thus for fixed
\(i\) we can choose \(j\ne i\) so that \(z_i,c_j\) are comparable and
\(z_j,c_i\) are comparable. Necessarily \(z_i<c_j\) and \(z_j<c_i\).
If \(c_i<c_j\), this makes \(z_j<c_j\) inside part \(j\), a contradiction.
The other order on \(C\), and the orientation \(y<z_i\), follow by symmetry.
Assign each remaining point a fresh wholly incomparable part. This last
argument is the locally finite extension principle also appearing in
[Hollom, Lemma 4.6 and Proposition 4.3](https://arxiv.org/pdf/2607.02500#page=25).

**A sufficient condition stated just in terms of the blocks.** Suppose
every nonempty cap has its greatest point below some point of each later
core. No uniform bound on cap sizes or on distances between interacting
blocks is needed. Then each group \(E_G\) lies in one original block.
Indeed, if low caps at \(i<k\) had the same past, \(k\) would be inactive.
Some \(y\in L_k\) would lie above the cap at \(i\) and thus above the
entire selected past of \(k\). This contradicts property (2).

Each patch is now the union of at most two chains, the cap group and a finite
subset of one selected block. Its actual finite matching problem is bipartite.
Take a maximum matching of its incomparability graph and a minimum vertex
cover. By finite König duality, the cover contains one endpoint of each
matched edge and no unmatched vertices. Its complement is a chain. The
matched pairs and unmatched singletons meet that chain once per part. This
allows the representatives on the cap side to change. It works even when all
candidate slots on the original chain would be occupied.

Under this block condition a low-cap conflict \(u\parallel c\), with
\(u\in E_i\) and \(c\in C_j\), can occur only at **consecutive original
indices** \(i<j\). There is no active index strictly between them as shown
above. If \(i<k<j\) were inactive, take \(y\in L_k\) above \(u\) and use
(2) again. In particular, for a dense index these patches have no conflict
edges. The low caps form a chain under the block condition, and adding them
all to \(C\) preserves infinitely many witnesses for all remaining points.

## Where the fixed-chain matching fails

The following exact-width-three example has only one cap in each capped
block. The index order is \(D,(L_n+b_n)_{n\in\mathbb N}, A, X\), in that
order. Here \(D,A=(a_j)_{j\ge0},X\), and every \(L_n\) have type \(\omega\).
Make \(D\), then all the \(b_n\) in increasing order, then \(X\), into a
single chain. Order the \(L_n\) in ordinal sum. The remaining strict
comparisons across the named sets are precisely these:

* \(D<A\), and \(D\) is incomparable with the union of the \(L_n\).
* \(L_n<b_m\) exactly for \(n\le m\). For \(m<n\), \(b_m\) is incomparable
  with all of \(L_n\).
* All \(L_n<X\). All \(L_n<a_j\) for \(j\ge1\), while \(L_n\parallel a_0\).
* \(b_n<a_j\) exactly for \(n<j\); otherwise the two are incomparable.
  All of \(X\) is incomparable with all of \(A\).

These comparisons are transitive. In particular,
\(L_n<b_m<a_j\) gives \(n\le m<j\), so \(j\ge1\) as required.
The chains \(D\cup\{b_n\}\cup X\), \(\bigcup_n L_n\), and \(A\) give
the upper width bound. The triple \(a_0,b_0,\ell\), for any
\(\ell\in L_1\), gives the lower bound.

After deleting the caps, \(C=D\cup A\) satisfies (1) and (2). Each
\(L_n\) has earlier witnesses in \(D\), and \(X\) has earlier witnesses
in \(A\). All caps are low, in one group, and
\(N_C(b_n)=\{a_0,\ldots,a_n\}\). Any spinal partition with chain \(C\)
forces \(b_n\) to use \(a_n\) by induction, since the caps form a chain.
Every point of \(X\) is comparable with \(D\) and with every \(b_n\), so
it has no available part. Every finite set of demands can be met on \(C\):
give the named caps their diagonal representatives, use fresh \(A\)-points
for the named \(X\)-points, and fresh \(D\)-points for the named core points
in the \(L_n\).

The alternative spine \(D\cup\{b_n\}\cup X\) works globally. Pair \(b_n\)
with \(a_n\), biject the countably many points of the \(L_n\) to \(D\) to
form incomparable pairs, and keep \(X\) as singletons.

## The residual width at one cut

For an arbitrary group \(E_G\), if it occupies two indices \(i<k\), then
every member of \(L_k\) is incomparable with every low cap from the group
strictly earlier than \(k\). The earlier cap dominates the entire selected
past, the later core is inactive, and (2) rules out a core point above the
cap. Forward comparisons exclude the reverse order.

Thus if the origin indices of \(E_G\) have no greatest element, every finite
antichain of \(E_G\) extends by one later core point. If there is a greatest
origin, the same holds after setting aside its finite cap. At ambient width
three the residual group has width at most two. An infinite group can still
use every proposed representative on the following selected block, as the
example demonstrates. This leaves a genuine compatibility problem between
the width-two choice at the cut and the points that need its future parts.
The unrestricted countable width-three question remains open.
[Hollom, Question 3.1](https://arxiv.org/pdf/2411.16844#page=8)

The new cap results here are paper arguments, not fully formalized in Lean. The finite example was independently checked on three sizes for transitivity, width exactly three, and the displayed sets of representatives. No novelty claim is made.
