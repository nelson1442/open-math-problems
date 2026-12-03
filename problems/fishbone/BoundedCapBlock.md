# Adjoining one infinite bounded-deadline cap block

Let \(P\) be countable of width at most three and let \(C=D+A\) be a
chain, where \(A=(a_0<a_1<\cdots)\). A set \(E\) of caps outside \(C\)
has width at most two. All caps dominate \(D\). For each \(e\in E\),
\(e\parallel a_j\) for \(j<d(e)\), and \(e<a_j\) for \(j\ge d(e)\),
where \(d(e)<\infty\). All points outside \(C\cup E\) have infinitely
many incomparable points on \(C\). Thus \(d\) is order preserving on
\(E\). A spine is a chain meeting every part of an antichain partition.
All comparabilities and neighborhoods below are in the original poset.

The main one-block result allows an infinite bounded-deadline chain ideal
of arbitrary order type, finite deadline sublevels among the remaining
caps, and one later chain accounting for all other points that lack
infinitely many witnesses in \(D\). The proof below also gives a reduction
for certain bounded ideals of width two when there are several later chains.

## Reduction to the strict common upper bounds

Choose a nonempty ideal \(B\) **of \(E\)** with deadlines bounded by a
finite integer. Write \(k=\max_{b\in B}d(b)\). Suppose \(B\) has a
spinal partition such that, for each \(b\in B\), infinitely many whole
parts lie in \(\uparrow_B b\). An infinite chain without a greatest
element satisfies this using singletons. An \(\omega\)-sum of nonempty
width-two posets also qualifies: take a spine in each summand and use
parts from strictly later summands. Width-two spines exist by the
Aharoni–Korman theorem. [Hollom, Question 3.1 and following paragraph](https://arxiv.org/pdf/2411.16844#page=8)

Let \(U=\{x:\forall b\in B,\ b<x\}\) and \(R=E\cap U\).
**A spine in \(U\) gives a spine in \(P\).** Concatenate \(D\), the
spinal chain of \(B\), and the spine of \(U\). Retain their original
parts, using singletons on \(D\).

* A remaining \(x\) below some \(b\in B\) is outside \(C\cup E\):
  the cap ideal contains all cap predecessors of \(b\), and no member
  of \(A\) is below a cap. Since \(x<a_j\) for \(j\ge k\), it has
  infinitely many incomparable points on \(D\).
* Any other remaining \(x\) is below no \(b\) and fails to dominate
  all of \(B\). Choose \(b\parallel x\). Every member of
  \(\uparrow_B b\) is incomparable with \(x\), so infinitely many
  whole parts of \(B\) are available. This includes each discarded
  \(a_j\) with \(j<k\). It also includes caps outside \(B\) that fail
  to dominate \(B\), even if they dominate an infinite part of it.

Enumerate the remaining points and give each a fresh eligible part.
Existing upper-region parts are preserved.

Inside \(U\) the selected core is \(A'=(a_j)_{j\ge k}\), the caps are
\(R\), and their new deadlines are \(\max(0,d(e)-k)\). Every member
of \(U\setminus(A'\cup R)\) dominates \(D\) and has an infinite
incomparable set on \(A'\). Therefore \(U\), and hence \(P\), has a
spine whenever \(\{e\in R:d(e)\le n\}\) is finite for every \(n\).
If \(R\) is infinite these deadlines are unbounded, so their finite
initial segments cover \(A'\); apply the [finite-sublevel terminal
theorem](InfiniteCapCut.md). If \(R\) is finite the [finite-insertion
lemma](FiniteCaps.md) applies. The condition concerns only the caps
above the entire bounded block. For example, it suffices to adjoin one
bounded-deadline cap chain without a greatest element as an ideal to a
cap poset whose deadline sublevels were finite. No complete comparability
between the adjoined chain and the old caps is required.

## Chains with a greatest element

Let \(B\) now be any infinite bounded-deadline chain ideal of \(E\).
Write \(N_B(x)=\{b\in B:b\parallel x\}\). For a point below no member
of \(B\), this is a final segment of \(B\). Suppose the union \(F\) of
all **finite** such neighborhoods, over points outside \(D\cup B\)
below no member of \(B\), is finite. Assume deadline sublevels of
\(E\setminus B\) are finite.

Retain \(B'=B\setminus F\) as singletons and let \(U'\) be its strict
common upper bounds. Here \(F\) is a final segment, so \(F\subseteq U'\).
A point outside the proposed spine regions that was below an original
member of \(B\) has its old infinitely many witnesses on \(D\), as in
the first case above. For any remaining point, its finite neighborhood
has disappeared or its infinite neighborhood still supplies infinitely
many \(B'\)-singletons. In the former case it lies in \(U'\). Set
\(k'=\max_{b\in B'}d(b)\). The caps of \(U'\) belong to
\((E\setminus B)\cup F\), so their shifted deadline sublevels are finite.
The same terminal argument supplies a spine for \(U'\). This proves the
single-chain extension under the stated uniform finiteness condition.

## An unbounded family of finite neighborhoods on a later chain

There is a second switch when \(B=\{b_0>b_1>\cdots\}\) has order
type \(\omega^*\). Consider the following one-block case:

* Deadline sublevels of \(H=E\setminus B\) are finite.
* Apart from \(C\cup E\), there is one specified later chain \(X\)
  above \(D\). Every other point has infinitely many incomparable
  points in \(D\). Points of \(X\) have infinitely many incomparable
  points in \(A\), by the starting hypotheses.

In particular no \(x\in X\) is below a cap or a point of \(A\), since
either comparison would put \(x\) below a tail of \(A\). The other
points with witnesses in \(D\) may be set aside and assigned fresh
\(D\)-singletons at the end. In the reduced poset none of \(H,A,X\)
lies below a member of \(B\), so the constructions use no \(D\)-slots.

The finite neighborhoods in \(B\) of members of \(A\) have finite union:
only the first \(k\) points of \(A\) can have any. This also holds for
\(H\). Partition \(H\) into two chains by Dilworth. Each chain has
finite principal ideals because the deadline sublevels of \(H\) are
finite. In either chain the elements with finite \(B\)-neighborhood
have a least element if the set is nonempty. Its neighborhood contains
all the others, by the forward comparisons. Hence, if the preceding
uniform-finiteness result fails here, the finite neighborhoods of points
of \(X\) must have unbounded sizes.

Choose \(x_n\in X\) with their finite \(N_B(x_n)\) strictly increasing
in size. These neighborhoods are initial segments in the enumeration
\(b_0,b_1,\ldots\), and their union is \(B\). The \(x_n\) form a strictly
descending sequence, since lower points of \(X\) have larger neighborhoods.
Let
\[
 X^+=\{x\in X:\exists n,\ x_n\le x\},\qquad X^-=X\setminus X^+.
\]
Let \(H^-\) and \(A^-\) consist of the caps in \(H\) and the points in
\(A\), respectively, strictly below every \(x_n\). The set \(A^-\) is
finite: the incomparable points of \(A\) for \(x_0\) form a tail.

**The caps in \(H^-\) form a chain.** Every such cap is incomparable
with every member \(b\) of \(B\). It cannot lie below \(b\) by the
ideal property. If it were above \(b\), then \(b<x_n\) for every \(n\),
contrary to exhaustion of \(B\) by the \(N_B(x_n)\). Two incomparable
members of \(H^-\) would therefore give three incomparable caps.

**The lower region \(H^-\cup A^-\cup X^-\) has a spine**, even if its
width is three and \(X^-\) is nonempty. If \(H^-\) is finite, this is
a finite insertion into the chain \(X^-\). Otherwise \(H^-\) is a chain
of type \(\omega\), and its deadlines tend to infinity by finite sublevels.
Every point of \(A^-\) is therefore incomparable with a tail of \(H^-\).
An \(x\in X^-\) that fails to dominate all of \(H^-\) is likewise
incomparable with a tail of \(H^-\), since \(x\) is below no cap.
Take \(H^-\) followed by those points of \(X^-\) above all of \(H^-\)
as the spinal chain. Give each remaining lower-region point a fresh
incomparable singleton of \(H^-\). This proves the claim without any
restriction on how \(A^-\) compares with \(X^-\).

Take this lower-region spine. Precede it by \(D\) and
follow it by the entire chain \(X^+\) of singletons. These three chains
concatenate by definition. Every remaining \(b\), \(h\), or \(a\) is
incomparable with all \(x_n\) from some index onward: it fails to be
strictly below some \(x_n\), and no \(x_m\) can be below it. Assign
these points fresh \(x_n\)-singletons in countable order. This explicitly
covers the discarded bounded caps, the discarded part of \(A\), and
the caps outside \(H^-\). Every point of the later chain already belongs
to a spinal part. Combining the two switches proves the reverse-\(\omega\)
one-block case with one arbitrary later chain. No condition on the sizes
of the finite neighborhoods or on the mutual incomparabilities of \(A,X\)
is needed beyond the starting hypotheses.

## Three forward chains with a well-ordered middle chain

The previous reduction extends to arbitrary order type of \(B\) by the
following auxiliary result. Suppose a countable poset is partitioned into
three chains \(L,M,T\), where all cross-chain comparisons point forward
in this displayed order and \(M\) is well-ordered. There exists a chain
\(K\) such that every point outside \(K\), with finitely many exceptions,
has infinitely many incomparable points on \(K\). In particular this
poset still has a spine after **any finite insertion**. To see the last
implication, remove the finitely many exceptional points outside \(K\),
then apply the finite-insertion lemma to them and the new points together.

First, for just \(M,T\), remove the finite terminal suffix of \(M\) that
leaves it empty or without a greatest element. Such a suffix always
exists in a well-order, since infinitely many successive removals of
greatest elements would give a descending sequence. If the remainder
\(M'\) is empty select \(T\); otherwise select \(M'\) followed by the
points of \(T\) dominating all of \(M'\). Each omitted point of \(T\)
is incomparable with a whole nonempty, hence infinite, final segment of
\(M'\). This proves the assertion for two chains.

For three chains, perform the following operation on the current residual
subposet, always keeping the inherited chains and their names. If \(L\)
is finite, put it among the finitely many exceptions and finish by the
two-chain result. Otherwise consider the finite neighborhoods in \(L\)
of the points of \(M\cup T\). They are final segments of \(L\).
Those from \(M\) have finite union: their first owner in the well-order,
when present, has the largest such neighborhood.

If all the finite neighborhoods have finite union \(J\), retain
\(L'=L\setminus J\) and set \(J\) aside among the exceptions. Above
\(L'\) use the two-chain result on the members of \(M,T\) that dominate
it all. Every other point of \(M\cup T\) is incomparable with infinitely
many members of \(L'\). This terminates the construction.

Otherwise finite neighborhoods of points \(t_n\in T\) can be chosen of
strictly increasing sizes. Again \(t_0>t_1>\cdots\). Permanently select
\(T^+=\{t\in T:\exists n,\ t_n\le t\}\). Continue inside the common
strict lower bounds of all \(t_n\). Every point discarded at this step
outside \(T^+\) is in \(L\cup M\) and has infinitely many actual
witnesses: it fails to be below some
\(t_n\) and, by forward comparisons, is incomparable with all subsequent
\(t_m\). Every point carried forward is strictly below every selected
member of \(T^+\).

At a limit ordinal take the intersection of the residual subposets.
The hypotheses persist under restriction. This recursion terminates at
a countable ordinal: each nonterminal step permanently removes a new
member of the countable chain \(T\), so it cannot run through all of
\(\omega_1\). All the permanently selected chains, together with the
chain from the terminating step, form one chain. Any omitted point lost
at a nonterminal step has infinitely many witnesses that were permanently
selected at that step. Only the terminating step can create finitely many
exceptions. This proves the auxiliary result.

**One bounded cap chain and one later chain, both of arbitrary order
type.** Keep the two one-block assumptions above, but allow any infinite
bounded-deadline chain ideal \(B\). The uniform-finiteness case was
already proved. Otherwise the descending \(x_n\) still exist, since the
finite neighborhoods supplied by \(A,H\) have finite union. This time
\[
     B^*=\bigcup_n N_B(x_n)
\]
may be a proper final segment of \(B\). It is nonempty; \(B_0=B\setminus
B^*\) lies below all \(x_n\). Every member of \(H^-\) is incomparable
with every member of \(B^*\) by exactly the previous argument. Thus
\(H^-\) is a well-ordered chain, finite or of type \(\omega\). The
lower region consists of \(B_0,H^-,X^-\) and the finite set \(A^-\).
The first three chains have only forward comparisons in that order.
Apply the auxiliary result and its finite-insertion conclusion to
obtain a spine of the lower region. Concatenate with \(D\) and \(X^+\).
Every remaining member of \(B^*,H,A\) is incomparable with a tail
of the selected \(x_n\), and points set aside with infinitely many
\(D\)-witnesses receive fresh \(D\)-singletons. The lower spinal parts
are never used as slots, which preserves them even when they contain
three points.

## A sufficient condition with two later chains

For \(B\) of type \(\omega^*\), replace the single \(X\) by a later set
\(Y\) above \(D\) that is wholly incomparable with \(A\). It has width
at most two, by adding a point of \(A\) to any antichain of \(Y\). As
before, every other outside point must have infinitely many witnesses in
\(D\); set those points aside. If uniform finiteness fails on the
remaining poset, one of the two covering chains of \(Y\)
supplies a descending \(x_n\) as before. Set
\[
                    V=\{y\in Y:\exists n,\ x_n\le y\}.
\]
A sufficient condition is a spinal partition of \(V\) with infinitely
many whole parts in \(\downarrow_V x_n\) for every \(n\). For instance
this holds if each \(x_n\) has finite incomparability degree in \(V\):
in any width-two spinal partition infinitely many distinct parts meet
the chain tail \(x_m\), \(m\ge n\). A point of one of those parts outside
\(\downarrow_V x_n\) must be incomparable with \(x_n\), so only finitely
many such parts are excluded.

The common strict lower bounds of all \(x_n\), aside from \(D\) and
points set aside for \(D\), belong to \(H\cup Y\). Each is incomparable
with every member of \(B\), by exhaustion and the absence of reverse
comparisons. Hence this lower region has width at most two. Its spine
lies below the entire spine of \(V\). Every remaining point \(z\) is
above none of the \(x_m\) and fails to be below some \(x_n\). Every
member \(v\le x_n\) of \(V\) is incomparable with \(z\): \(z<v\)
would give \(z<x_n\), and \(v<z\) would put some \(x_m\) below \(z\).
The stipulated whole parts of \(V\) provide infinitely many actual
choices. This proves a spine under the two-chain condition.

## A width-three obstruction to every finite trimming of the lower chain

Take \(B=\{b_0>b_1>\cdots\}\), \(H=\{h_0<h_1<\cdots\}\), \(B<H\),
and \(A=(a_j)_{j\ge0}\) of type \(\omega\). All \(B<A\); \(h_i<a_j\)
exactly for \(i<j\), with remaining pairs incomparable. Let \(X\) have
elements \(x_{n,t}\), with \(n,t\ge0\); order its \(n\)-levels in
reverse natural order and each level in increasing \(t\). Put
\[
 b_j<x_{n,t}\quad\Longleftrightarrow\quad j>n .
\]
Other \(B,X\) pairs are incomparable, and \(X\parallel H\cup A\).

To realize actual capped chain blocks, use a first \(\omega\)-chain
\(D\), then the cap origins in the order \(\omega^*+\omega\), then \(A,X\).
At each cap origin \(i\) place an \(\omega\)-core \(L_i\) below its cap.
Put all cores in ordinal sum, incomparable with \(D\), below \(A,X\),
and below exactly the caps at their own or later origins. Put \(D\)
below every cap and all of \(A,X\). These relations are transitive:
the \(B\)-predecessors of \(x_{n,t}\) form a down-set of \(B\) increasing
with \(x_{n,t}\), and all core points are already below \(A,X\).
The chains \(D+B+H,\ (\sum_i L_i)+A,\ X\) cover the poset. The triple
\(h_0,a_0,x_{0,0}\) gives the lower width bound. After removing caps
the chain \(D+A\) supplies the required infinite earlier witnesses.

For **any** finite deletion from \(B\), let \(m\) be the least index of
a surviving \(b_m\). Each \(x_{m,t}\) is then incomparable with exactly
that one surviving cap. These infinitely many comparable later points
cannot all enter distinct lower parts and none dominates the surviving
block. This defeats the lower-region allocation after every finite trim.

The chain \(D+X\) is an explicit spine. Pair \(b_j\) with \(x_{j,0}\),
use the triples \(\{h_j,a_j,x_{j,1}\}\), and pair the core points
bijectively with \(D\). Keep all other \(X\)-points as singletons.

The next interface has two later chains whose upper region \(V\) lacks
the stipulated coinitial whole parts. A point from the second chain can
block a part even when its representative is incomparable with the borrower.
The argument also leaves bounded-deadline ideals of more general shape
without the stated whole-part condition.
The general countable width-three conjecture remains open.

The results here are paper proofs; the unrestricted conjecture and a complete Lean formalization are not claimed.
