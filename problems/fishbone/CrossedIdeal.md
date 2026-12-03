# Cross-comparisons inside a bounded cap ideal

Use the countable width-three terminal setup of [TwoLaterChains.md](TwoLaterChains.md).
The old chain is \(D+A\), with \(A=(a_n)_{n\ge0}\) increasing. The width-two
cap poset \(E\) is above \(D\). Each cap \(e\) is incomparable with the
first \(d(e)\) points of \(A\) and below the rest. Every other outside
point has infinitely many incomparable points on \(D+A\). An ideal in
the statements below is downward closed in \(E\); directedness is stated
separately. Let \(I\) be a bounded-deadline ideal and \(H=E\setminus I\).
For the structural reduction assume \(H\) is infinite and its deadline
sublevels are finite. Cross-comparisons inside \(I\) are unrestricted.

## A sufficient condition on either side of the deadline cut

Let \(J\) be a directed ideal in \(E\) with no greatest element. Suppose
that for every \(e\in J\) there is a \(t\in J\), \(t\ge e\), with
\[
                 J\setminus\uparrow_J e\ \subseteq\ \downarrow_J t.       \tag{1}
\]
This is the standard purity condition. Every proper initial segment misses
some \(e\) and is contained in the left side; a point strictly above \(t\)
therefore strictly bounds it. Conversely the strict upper bound of that
left side and \(e\) have a common upper bound in \(J\).
[Assous and Pouzet, Definition 21](https://arxiv.org/pdf/1712.09442)

**Whole-part consequence.** For every \(e\), every antichain partition
of \(J\) has infinitely many parts wholly in \(\uparrow_J e\). Choose
an infinite strictly increasing sequence above \(t\). Its members have
distinct parts, and no member of \(J\setminus\uparrow_J e\) can share any
of those parts, by (1). The known width-two theorem supplies a spinal
partition to which this applies. [Hollom, Question 3.1](https://arxiv.org/pdf/2411.16844#page=8)

Here are two terminal applications.

* If \(I\) itself satisfies the directedness, endpoint, and purity
  hypotheses, it has the whole upper parts required by the [bounded-ideal
  reduction](BoundedCapBlock.md). Its strict common upper caps lie in
  \(H\), with finite deadline sublevels. Thus \(P\) has a spine. One can
  also first remove a finite final subset of \(I\) if the remaining ideal
  satisfies these hypotheses: moving those finitely many caps to \(H\)
  preserves the finite-sublevel condition.
* If the deadlines on \(J\) are unbounded, \(P\) has a spine **regardless
  of the internal order of the bounded caps**. This implication only needs
  a spinal partition of \(J\) with the whole-part consequence, and does not
  require finite sublevels off \(I\). Indeed let \(W\) be the strict common
  upper bounds of \(J\). No cap can dominate unbounded deadlines, and each
  \(a_i\) is incomparable with some cap in \(J\). Thus each \(w\in W\)
  lies outside \(C\cup E\), dominates \(D\), and is incomparable with a
  tail of \(A\) (an infinite convex subset of \(\omega\)). A common tail
  point extends every finite antichain of \(W\) by one, so \(W\) has
  width at most two. Take spines of \(J,W\), preceded by \(D\).
  A remaining point below some cap of \(J\) lies outside \(C\cup E\),
  by the ideal property and the order of cap comparisons, and is below
  a tail of \(A\). It therefore has infinitely many \(D\)-witnesses.
  Any other remaining point \(x\) is below no cap of \(J\) and fails to
  dominate some \(e\in J\). Every member of \(\uparrow_J e\) is then
  incomparable with \(x\). Assign each remaining point a fresh eligible
  whole part in countable order.

A direct certificate for the second application is a sequence of
incomparable pairs \(P_n\) in \(E\), with every member of \(P_n\) below
every member of \(P_{n+1}\) and unbounded deadlines along the sequence.
Take \(J=\bigcup_n\downarrow P_n\). It is directed and has no greatest
element. For \(e\in J\), choose a pair \(u,v\) above \(e\) and then a
common upper bound \(t\) in the next pair. A point \(z\not\ge e\) cannot
be above \(u\) or \(v\). By width two it must be comparable with at least
one of them, hence is below \(t\). This proves (1). The same argument
applies to a directed bounded ideal with an incomparable pair in each
principal upper cone.

## What remains when purity fails

Choose an infinite ascending chain of high caps with unbounded deadlines.
Such a chain exists in \(H\) by width two and finite deadline sublevels.
Let \(J\) be its generated ideal. It is directed and has no greatest
element. If (1) fails, choose a point witnessing failure and then choose
a high cap \(e\) on the generating chain above it. Failure persists when
the point is increased: the complement of the upper cone only grows.
We may choose \(d(e)\) larger than the bound on \(I\).

**The cone \(T=\uparrow_J e\) is a cofinal chain of type \(\omega\).**
If it contained an incomparable pair, their common upper bound in \(J\)
would give (1) for \(e\), by the certificate argument. Its points are all
high, each with only finitely many predecessors inside \(T\) by deadline
sublevels. It is cofinal by directedness. The remaining points are the
lower region \(L=\{l:l<e\}\) and the single chain
\(Z=\{z:z\parallel e\}\); an incomparable pair in \(Z\) would extend
with \(e\) to a triple. Every \(z\) is below some member of \(T\) and
above none. The elements of \(Z\) have no common upper bound in \(J\),
since a common bound together with \(e\) would bound all of \(J\setminus T\).
Thus severe cross-comparisons do not require more than one chain of
blockers once the cofinal cap chain has been chosen. The lower region
may still have width two.

There is an **exact test for this ideal to supply cofinal whole parts**.
It involves a choice of spine and an allocation in the lower region.
Write \(T=(t_0<t_1<\cdots)\). For a choice of \(p=t_m\) put
\[
 L_p=\{z:z<p\},\qquad Z_p=\{z:z\parallel p\},\qquad
 T_p=\{t_m,t_{m+1},\ldots\}.
\]
These three sets partition \(J\). For \(z\in Z_p\), let \(\delta_p(z)\)
be the number of points of \(T_p\) incomparable with \(z\); they are a
nonempty finite initial segment. The test consists of the following.

1. Choose \(p\) and a spinal partition of \(L_p\). Assign a subset of
   \(Z_p\) injectively to incomparable **singleton** lower parts.
2. For the remaining blockers let \(c(n)\) count those with
   \(\delta_p(z)\le n\). Require
   \[
                      c(n)\le n\quad(n\ge0),\qquad
                      n-c(n)\longrightarrow+\infty .                   \tag{2}
   \]

For necessity, a partition with cofinal whole parts has a spine point
\(p\in T\), by taking a part wholly in \(T\). Every member of \(T_p\)
is then a representative: a representative at or below \(p\) is
comparable with it, and every representative above \(p\) lies on the
chain \(T_p\). Removing all \(Z_p\)-members from their parts leaves
a spinal partition below \(p\) and singleton parts on \(T_p\). No
blocker can represent another blocker, since none can be selected
together with \(p\). A lower part receiving a blocker must previously
have been a singleton, by width two in \(J\). Infinitely many \(T_p\)
slots remain unused by blockers, because the original partition has
infinitely many parts wholly in \(\uparrow_J p=T_p\). Counting the first
\(n\) slots proves (2).

Conversely, (2) allows an infinite set of \(T_p\)-slots to be reserved.
Choose increasing one-based positions \(s_j\) such that \(n-c(n)\ge j\)
for all \(n\ge s_j\). In every prefix there are at least \(c(n)\)
unreserved slots. Assign the remaining blockers in nondecreasing deadline
order to distinct unreserved slots (every sublevel is finite). The
reserved singletons are cofinal in \(T_p\), hence in \(J\), as required.
In particular the numerical test with no lower assignments is sufficient;
the exact test allows lower assignments and a choice of \(p\). It does
not assert those choices always succeed.

One concrete sufficient test avoids searching for the partial matching:
for the chosen lower partition, count in \(c(n)\) only those blockers
with **finitely** many eligible lower singleton parts. If (2) holds for
them, send them to upper slots. The other blockers can then take fresh
lower singletons in countable order.

## A sharp obstruction and a change that repairs it

In the width-two ideal \(K\) take \(p_0<p_1<\cdots\) and \(t_0<t_1<\cdots\)
with only \(p_i<t_j\) for \(i<j\) across chains. The terminal cone at
\(t_0\) is the \(t\)-chain. For fixed \(m\) the \(p_i\), \(i\ge m\),
are the blockers of \(t_m\); their deadlines in \(T_{t_m}\) are
\(i-m+1\). A spinal chain with cofinal whole parts selects some \(t_m\)
and can select at most \(m\) of the \(p_i\). Among the first \(n\)
points \(p_0,\ldots,p_{n-1}\), all but at most \(m\) therefore need
distinct slots \(t_i\) with \(i<n\). There are at most \(m\) singleton
\(t\)-slots in total. This rules out the supply of cofinal whole parts.
In particular directedness, width two, and a cofinal chain alone do
not replace (1).

Now adjoin a chain \(M\) of type \(\omega\), wholly below the \(t\)'s
and wholly incomparable with the \(p\)'s. The poset still has width two
and the same nonpure terminal cone. Pair the \(p_i\) bijectively with
\(M\) and keep every \(t_i\) as a singleton. This gives a spine with
cofinal whole parts. Thus purity is sufficient but not necessary, and
the raw deadline counts for the blockers alone cannot be a necessary test.

For an exact-width-three terminal example defeating **both** earlier
bounded-ideal shortcuts, let \(Q\) be an \(\omega\)-sum of two-element
antichains and set \(I=Q+K\). Give all of \(I\) deadline zero. Adjoin
a high chain \(h_0<h_1<\cdots\) with \(d(h_n)=n+1\), above \(Q\) and
every \(p_i\), but with \(t_i<h_j\) precisely when \(i<j\), and other
\(t_i,h_j\) pairs incomparable.
Use the required comparabilities to \(A\); take a further
\(\omega\)-chain \(X\) above \(I\) and wholly incomparable with \(H\cup A\).
Put an initial \(\omega\)-chain \(D\) below all these sets.

The cap-chain preparation from [TwoLaterChains.md](TwoLaterChains.md)
cannot hold. If a proposed bounded chain selects a member of \(Q\),
its twin has exactly one incomparable selected point. If it avoids \(Q\),
every member of \(Q\) lies below the whole proposed chain, with no
incomparable selected point. The ideal \(I\) also has no partition with
cofinal whole parts, by the preceding counting argument: \(Q\) lies
below all of \(K\), so it gives the \(p_i\) no additional options.
Every unbounded-deadline generating chain produces \(J=E\). Even this
ideal fails purity: the \(t_i\) are all incomparable with \(h_0\) and
have no common upper bound. At the pivot \(h_0\), upper slots alone
are saturated. But the lower region is \(Q+\{p_i\}\), where every \(p_i\)
can be a singleton on a spine. These singletons take the \(t_i\), so the
exact test succeeds with all high slots reserved.

Explicitly, use \(D\), one representative per twin pair in \(Q\), the
whole \(p\)-chain, and \(H\) as the spine. Keep the twin pairs, pair
\(p_i\) with \(t_i\), and use triples \(\{h_i,a_i,x_i\}\). Three chains
cover the example: one lane of \(I\) followed by \(H\), the other followed
by \(A\), and \(X\), with \(D\) prepended to the first lane. The triple
\(h_0,a_0,x_0\) attains width three. To realize separate capped blocks,
linearly order the cap origins respecting the displayed orders (interleave
\(p_i,t_i\) in index order). Insert an \(\omega\)-core before each cap.
Put the cores in ordinal sum, below all caps at their own or later origins,
below \(A,X\), and incomparable with \(D\) and earlier caps. These
comparisons are transitive; the cores extend the third covering chain
before \(X\). Pair them bijectively with \(D\) in the displayed spine.
After cap deletion \(D+A\) gives the earlier witnesses for all omitted points.

For comparison, put the deadline cut of the shorter cap poset \(Q+K\)
itself between the \(p\)- and \(t\)-chains: give \(Q,\{p_i\}\) deadline
zero and \(d(t_i)=i+1\). Now every high-generated ideal is \(Q+K\).
The counting obstruction still rules out the whole-part supply in every
such ideal, while the bounded ideal \(Q+\{p_i\}\) is pure and has no
greatest element. This shows why the high test alone cannot settle
even the terminal theorem.

The same placement handles arbitrarily many successive crossing lanes.
After any width-two prefix \(Q\) take \(\omega\)-chains \(W_0,\ldots,W_m\),
\(m\ge1\). Nonadjacent lanes are completely ordered forward; between
adjacent lanes set \(w_{i,n}<w_{i+1,j}\) exactly for \(n<j\), with all
remaining pairs incomparable. These relations are transitive and the two
parities give a two-chain cover. Only \(W_m\) has unbounded deadlines,
with \(d(w_{m,n})=n+1\); give \(Q\) and the lower lanes deadline zero.
Through any even-indexed lane \(W_{2k}\), keep the full even lanes as
representatives and match each earlier odd lane diagonally to the even
lane immediately below it. Keep a spine of \(Q\). The final even lane
is a cofinal chain of untouched singletons in that initial region.
For even \(m\) this gives the unbounded-deadline switch on \(E\);
for odd \(m\) it gives the bounded-ideal reduction through \(W_{m-1}\).
If the lanes below \(W_0\) instead have indices \(\ldots,-2,-1\) with
no first lane and \(W_0\) is high, match each negative odd lane to the
even lane immediately below it. Every lower lane is covered while
\(W_0\) remains available. These conclusions use the specified
nonadjacent comparisons; arbitrary crossings have not been reduced
to this layered order.

In the previous exact-width-three example blocking every descending
upper-region choice, \(J=B+H\) is already a chain with unbounded
deadlines, so (1) holds. Its common strict upper region is the later
\(Z\)-chain (or \(Z'\) in the expanded realization). Thus the proof
uses no nonexistent whole parts below the descending \(x_i\).

The remaining discriminator is simultaneous failure: if all high-generated
ideals fail the lower-allocation test, must the bounded side contain a
usable ideal or admit a different spine switch? The general terminal case
and the general width-three conjecture remain open.
[CrossedIdeal.lean](CrossedIdeal.lean) verifies
the width-two comparison behind the purity certificate, its converse
cone conclusion, and the forced selection of a terminal chain tail.

The companion lemmas were independently checked with Lean 4.3.0. The allocation theorem and spine construction are paper proofs; no novelty or general solution is claimed.
