# Spines for chain blocks with a countable scattered index

**Theorem.** Let a countable poset \(P\) of finite width \(w\) have a partition
\((B_i)_{i\in I}\) into nonempty chains without greatest elements. Assume that
\(I\) is a countable scattered linear order and that whenever \(i<j\), any
comparison between \(B_i\) and \(B_j\) points from \(B_i\) to \(B_j\).
There is a chain \(C\subseteq P\) such that every point in \(P\setminus C\)
is incomparable with infinitely many members of \(C\). In particular \(P\)
has a spine. This includes \(I=\sum_{n\in\omega^*}\mathbb Z\).

The forward-comparison hypothesis permits arbitrary incomparabilities across
the blocks. Scatteredness is required of the index order, and the blocks
themselves may be dense. The empty poset is immediate. The argument below
treats nonempty posets.

## An invariant for suborders

Two nonempty chains are *mutually cofinal* if each point of either chain is
at or below some point of the other. Equivalently, the chains generate the
same downward closure. A region \(R\) will have a finite list \(\mathcal A_R\)
of nonempty chains in \(R\), each without a greatest element, with the following
property. For every nonempty upward-closed \(V\subseteq R\), there is a
nonempty chain \(K\subseteq V\), without a greatest element, such that

1. every \(y\in V\setminus K\) is incomparable with infinitely many points of \(K\), and
2. \(K\) is mutually cofinal with some \(A\in\mathcal A_R\).

A single chain without a greatest element has this property with itself as the
sole entry. Every nonempty upper subset is a cofinal final segment.

## Composition over a subset of the integers

Suppose \(R\) is partitioned into regions \(R_j\), \(j\in J\subseteq\mathbb Z\),
each with the stated property, and cross-region comparisons point forward.
We prove the same property for \(R\). Write \(A<y\) when every point of \(A\)
is strictly below \(y\). For a chain in an earlier region, this test on a
later point \(y\) depends only on the chain's downward closure.

Fix a nonempty upper subset \(V\) of \(R\). At the cut after \(t\in J\), allow
a pair \((r,A)\), where \(r\le t\) and \(A\in\mathcal A_{R_r}\), when both
of the following hold.

* Some chain in \(V\cap R_r\) is mutually cofinal with \(A\).
* No point \(y\in R_j\), for \(r<j\le t\), satisfies \(A<y\).

Also allow an empty state precisely when \(V\) misses every region up to this
cut. The second test can use all of \(R_j\). A point bounding \(A\) would lie
above a point of its representative in \(V\) and would therefore belong to \(V\).

**Finitely many states.** Even before imposing the first test, at most \(w\)
distinct origins \(r\) can satisfy the second test at a fixed cut. Otherwise
choose \(w+1\) such origins and one candidate chain from each. Starting with
the latest origin, select one point in each chain, working backwards. No
previously selected later point bounds the current candidate chain. For each
later point, choose a witness in the current chain that fails to lie below it.
Take the largest of the finitely many witnesses. This point is below none of
the later points, and forward comparisons rule out being above any of them.
This constructs an antichain of size \(w+1\). For each of the at most \(w\)
origins there are only finitely many candidate chains.

**Transitions.** On entering \(R_j\) from state \((r,A)\), form
\[
W=\{y\in V\cap R_j:A<y\}.
\]
For an empty incoming state take \(W=V\cap R_j\). If \(W\) is empty, retain
the incoming state. Otherwise apply the property of \(R_j\) to its upper
subset \(W\), select a witnessing chain \(K_j\), and replace the state by
\((j,A')\), where \(K_j\) and \(A'\in\mathcal A_{R_j}\) are mutually cofinal.
Each transition gives an allowed state at the new cut. In particular, if
\(W\) is empty for a nonempty input, no point of the whole region bounds the
incoming chain.

Every cut has an allowed state. For a nonempty prefix of \(V\), start at any
region of that prefix meeting \(V\), apply its property to the local upper
subset, and run the transitions through the finitely many remaining regions
to the cut. The empty-prefix case uses the empty state. Every finite interval
of transition constraints can therefore be satisfied. At a first region,
if present, impose the transition from an empty input there as well.
Compactness of the product of the finite state sets gives a coherent sequence
on all of \(J\). Choose witnesses for its transitions.

**Realization and coverage.** Every nonempty state in this sequence comes from
an actual selected \(K_r\). A state labeled by \(r\) can only be introduced
at \(r\), and the interval from \(r\) to the cut is finite. The union \(K\) of
the selected chains is a chain. At a change of state, every point of the new
chain lies above all of the previous selected chain, by mutual cofinality.
Transitivity through the finitely many intervening regions proves comparability
for any two selected points. The union is nonempty since \(V\ne\varnothing\),
and has no greatest element since each selected chain has none.

For \(y\in V\setminus K\), if \(y\) belonged to \(W\) when its region was
processed, its local witness supplies infinitely many incomparable points.
Otherwise the incoming state was nonempty and \(y\) failed to bound the actual
chain \(K_r\) representing it. Forward comparisons make \(y\) incomparable
with a nonempty final segment of \(K_r\). That segment is infinite.

**A finite list of outputs independent of \(V\).** If there is a last selected
region \(r\), the output is mutually cofinal with its final candidate \(A\).
No later point of \(R\) bounds \(A\). The backwards antichain argument above,
using all regions after \(r\), bounds the number of possible such origins by
\(w\). Retain every such candidate from their finite lists.

If there is no last selected region, the selected indices are unbounded above
in \(\mathbb Z\). Fix a cover of \(R\) by \(w\) chains, using finite-width
Dilworth. Some cover chain \(D\) meets \(K\) at unboundedly many indices.
Then \(K\cap D\) is cofinal in both \(K\) and \(D\). Indeed, take an intersection
point in a strictly later region than the point to be bounded and use the order
on the relevant chain. Retain all cover chains meeting unboundedly many indices.
There are at most \(w\) of them, each without a greatest element. Together the
two lists establish the invariant for \(R\).

## The reverse-omega case and Hausdorff induction

For a region of integer-indexed chain blocks, the preceding construction gives
at most \(2w\) output candidates. There are at most \(w\) possible terminal
origins, each supplying one original block, and at most \(w\) cofinal cover
chains. In a reverse-\(\omega\) sequence of these regions, a cut has at most
\(w\) possible nonempty origins and hence at most \(2w^2\) nonempty states.
This gives 18 at width three. The origin realized inside one region replaces
the last selected block, even when that region contributed a chain running
cofinally through infinitely many blocks.

For the full theorem, use Hausdorff's description of countable scattered
orders by iterated integer sums starting from singletons and the empty order.
Omit empty summands. At each rank the nonempty summands are then indexed by a
subset of \(\mathbb Z\). Their induced regions inherit finite width and the
forward-comparison condition, so the composition argument applies by induction.
[Bloom and Ésik, *Algebraic Linear Orderings*, §2, p. 5](https://arxiv.org/pdf/1002.1624#page=5)

Finally apply the invariant with \(V=P\) and enumerate \(P\setminus C\).
Give each point a previously unused incomparable representative on \(C\).
Each step has infinitely many choices and only finitely many exclusions.
The pairs so obtained, with the unused singletons on \(C\), form the required
antichain partition.

The existence of the specified block decomposition is a hypothesis. The
general finite-width fishbone question, already open at countable width
three, asks about posets without this hypothesis. [Hollom, Question 3.1](https://arxiv.org/pdf/2411.16844#page=8)

## Formal-check scope

[BlockAntichains.lean](BlockAntichains.lean) checks transitivity and the finite antichain lifting step underlying the state bound, using Lean 4.3.0. The compactness argument and the scattered-order induction above are paper proofs, not part of that Lean file. No novelty claim is made here.
