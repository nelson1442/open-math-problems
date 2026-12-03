# Spines for chain blocks with arbitrary countable index

**Theorem.** Let \(P\) be a countable poset of finite width. Suppose it is
partitioned into nonempty chains \(B_i\) without greatest elements, indexed
by a linear order \(I\), and if \(i<j\), all comparisons between \(B_i\) and
\(B_j\) point forward. There is a chain \(K\subseteq P\) such that every
\(y\in P\setminus K\) is incomparable with infinitely many points of \(K\).
In particular, \(P\) has a spine. This covers \(I=\mathbb Q\) and permits
incomparabilities between blocks. The index is countable because the
blocks are nonempty. The empty poset is immediate.

**Why a last-origin rule fails.** Partition \(\mathbb Q\) into three dense
colors, put an \(\omega\)-block at every rational, completely order blocks
of the same color by index, and make distinct colors incomparable. The width
is exactly three. Fix a cut immediately after a rational \(t\). For every
\(r<t\), some \(s\in(r,t)\) has the same color as \(r\), so every point of
\(B_s\) bounds \(B_r\). The discrete rule that permits an origin only while
no intervening point bounds it therefore permits only \(t\) as an origin.
Yet a spine using a different color has no selected point at \(t\) and has
selected blocks cofinal below \(t\). Its omitted points each have infinitely
many actual incomparable representatives. The dense proof below recovers
this kind of cofinal run in a general forward decomposition.

## The invariant used in composing intervals

Say that a region has property \((*)\) when it has a finite list of
nonempty chains without greatest elements with the following property.
For each nonempty upward-closed subset \(V\) of the region, there exists a
nonempty chain \(K\subseteq V\), without a greatest element, such that
every point of \(V\setminus K\) has infinitely many incomparable points
on \(K\), and \(K\) is mutually cofinal with a chain on the list. Mutual
cofinality means that every point of either chain is at or below a point
of the other. Each original block satisfies \((*)\) with itself on the list.

We use the discrete composition lemma: a forward decomposition into regions
with \((*)\), indexed by a subset of \(\mathbb Z\), has \((*)\) if the
whole poset has finite width. Its proof uses a finite list of possible
states at each cut. [Discrete composition proof](ScatteredBlockIndices.md)

## Uniform comparisons on a dense interval

Suppose a convex part of \(P\) in the index order is grouped into nonempty
regions \(R_t\) on a dense linear order. Cross-region comparisons point
forward. Partition \(P\) into \(w\) chains by finite-width Dilworth, and
call the chain of a point its color.

Inside any nonempty open interval without endpoints, one can find a
nonempty open subinterval \(J\) with the following two properties.

1. Each color occurring on \(J\) occurs in a dense set of its regions.
2. For each ordered pair of occurring colors \(a,b\), either every
   \(a\)-point is below every \(b\)-point in a strictly later region, or
   there are no such forward comparisons.

For (1), process the finitely many colors. If the current support is not
dense, pass to an open interval missing it. For (2), process the finitely
many ordered pairs. If \(x\) of color \(a\) in \(R_u\) fails to be below
\(y\) of color \(b\) in \(R_v\), with \(u<v\), restrict to \((u,v)\).
Any comparison \(x'<y'\) of the indicated colors at distinct interior
regions would give \(x<x'<y'<y\) by the two color chains. Each restriction
preserves the properties already obtained.

On \(J\), write \(a\to b\) for universal forward comparison. This is a
preorder. Reflexivity follows from the color chains. For transitivity,
insert a point of the intermediate color in a region strictly between the
two regions being compared. A comparison \(x\le y\) *inside a single
region* also implies \(\operatorname{color}(x)\to\operatorname{color}(y)\).
Indeed, insert an earlier point of the first color and a later point of
the second. The resulting forward comparison forces the universal case in
(2). In particular, the points of any maximal equivalence class \(M\) of
this finite preorder form an upper subset within each region.

## Constructing the chain and its witnesses

Assume the individual regions on \(J\) have \((*)\). We show that their
union has \((*)\). Fix a nonempty upper subset \(V\), and write \(T\) for
the set of indices of regions meeting \(V\).

If \(T\) has a first index \(t_0\), apply \((*)\) there to \(V\cap R_{t_0}\)
and retain the resulting chain \(K_0\). Some color \(b\) occurs cofinally
on \(K_0\), since a finite union of noncofinal subsets of a chain is
noncofinal. Take any maximal equivalence class \(M\) above \(b\). Every
point of color in \(M\) at a later index lies above the whole of \(K_0\)
and belongs to \(V\).

If \(T\) has no first index, some color \(b\) has points of \(V\) at a
coinitial set of indices in \(T\). Otherwise each color could be excluded
below some index of \(T\), and the smallest of these finitely many indices
would exclude all colors strictly below it. Choose a maximal class \(M\)
above \(b\). If \(s\) is strictly after some index of \(T\), all points of
colors in \(M\) at \(s\) belong to \(V\), by an earlier \(b\)-point of
\(V\).

For each \(s\) strictly after some index of \(T\), apply the local
property to the \(M\)-points of \(R_s\) when this set is nonempty.
These points form an upper subset. Take the union of the resulting local
chains, together with \(K_0\) in the first case. This union \(K\) is a
chain because the colors of \(M\) are mutually related in both directions.
Its support is cofinal to the right on \(J\), so it has no greatest element.

Consider any omitted \(y\in V\). The first region, when it exists, has its
local witnesses. At a subsequent region \(s\), an omitted \(M\)-point
also has local witnesses. For a point of color \(e\notin M\), maximality
gives \(M\not\to e\). Choose \(t\in T\) strictly earlier than \(s\).
There are infinitely many regions strictly between \(t\) and \(s\) with
an \(M\)-point, since the support of each occurring color is dense. At
each of these regions \(K\) contains an actual selected \(M\)-point.
None can be below \(y\), by (2), and none can be above \(y\), by the
forward-comparison hypothesis. These are infinitely many distinct witnesses.

Finally, some color chain \(D\), restricted to \(J\), meets \(K\) at a
cofinal set of indices. The intersection is cofinal in both \(D\) and
\(K\), by comparison on each chain with a point at a later index. The
color chains occurring on \(J\) thus furnish a finite list independent of
\(V\). Each has no greatest element by density. This proves \((*)\).
The same proof works on every nonempty open subinterval of \(J\).

## Passing to the full index order

Call a convex index set hereditary for \((*)\) if every nonempty convex
subset of it induces a region with \((*)\). These sets are closed under
concatenation over subsets of \(\mathbb Z\), by applying the discrete
composition lemma to each convex restriction.

Declare two indices equivalent when the closed interval between them is
hereditary for \((*)\). This is a convex equivalence relation. Transitivity
uses closure under finite concatenation. Each class is itself hereditary:
in a countable linear order one can exhaust the class in both directions
from a fixed index by coinitial and cofinal sequences, respecting endpoints.
The successive intervals, with one endpoint assigned to each neighboring
piece, are indexed by a subset of \(\mathbb Z\). Each such piece lies
inside a closed interval already known to be hereditary.

If there are two or more classes, no two distinct classes can be adjacent,
since their union would be hereditary. The quotient therefore contains a
nonempty open interval without endpoints. Apply the uniform-comparison
argument there, treating the classes as regions. The union of the classes
on the resulting \(J\) is hereditary. To see this, take any convex
restriction. If it stays inside one class use that class's hereditary
property. Otherwise it has at most two endpoint classes, possibly
restricted. Between them, after dropping any first or last class of the
restriction, there is an endpoint-free open subinterval of \(J\), where
the dense construction proves \((*)\). Finite concatenation handles the
endpoint pieces. This makes any two indices from different classes on
\(J\) equivalent, a contradiction. Hence the whole index is one class.

Apply \((*)\) to \(V=P\). Enumerate \(P\setminus K\) and assign each point
a fresh incomparable representative in \(K\). The pairs and unused
singletons partition \(P\) into antichains, each meeting \(K\).

The proof requires the stated chain-block decomposition. The general
finite-width problem, including countable width three, remains open.
[Hollom, Question 3.1](https://arxiv.org/pdf/2411.16844#page=8)

## Formalized steps

The companion Lean 4 file proves two lemmas used in the dense argument.
\(\texttt{uniformSubinterval}\) simultaneously makes a finite list of
ordered color pairs universal or empty on an open subinterval.
\(\texttt{freshEarlierWitness}\) extracts an actual incomparable point
outside any prescribed finite list from a cofinal run of selected points
with the stated comparison properties. The full theorem above is a paper
proof. [DenseComparisons.lean](DenseComparisons.lean)

Verified the companion lemmas with Lean 4.3.0 using `lean problems/fishbone/DenseComparisons.lean`. The full theorem is not formalized in that file. No novelty claim is made.
