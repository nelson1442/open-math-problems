# An infinite group of caps at one cut

Write \(N_B(x)=\{b\in B:b\parallel x\}\). Start with a chain \(C\) in a
countable poset and a group \(E\) of cap points outside \(C\). Assume that
all points outside \(C\cup E\) have infinitely many incomparable points on
\(C\). The results below treat one group. Interactions among several infinite
groups are outside these hypotheses. A spine is a chain meeting every member
of a partition into antichains.

## Exactly when the original chain can reserve infinitely many slots

Suppose that the options \(N_C(e)\), \(e\in E\), are finite initial segments
of one chain \(A=(a_0<a_1<\cdots)\subseteq C\), and let \(d(e)=|N_C(e)|\).
Assume \(e<e'\) implies \(d(e)\le d(e')\). These hypotheses apply at a
forward cap cut when the union of the finite neighborhoods is infinite:
the union is an initial segment of the next selected block, and every point
of the union has finitely many predecessors there. The cut localization is
proved in [FiniteCaps.md](FiniteCaps.md).

Let \(H(n)\) be the supremum of the lengths of finite chains in
\(\{e:d(e)\le n\}\), with \(H(n)=0\) for the empty set. Fix a set \(B\)
of allowed slots among the \(a_j\), and let \(b(n)\) count those among
\(a_0,\ldots,a_{n-1}\). The caps can all be assigned to allowed slots
with antichain fibers **if and only if** \(H(n)\le b(n)\) for every
\(n\ge0\).

For necessity, any chain of caps with deadlines at most \(n\) must use
distinct slots among the first \(n\). Conversely, define \(r(e)\) as the
greatest length of a chain ending at \(e\). This exists because every such
chain lies in the deadline sublevel at \(d(e)\), which has height at most
\(b(d(e))\). Give \(e\) the \(r(e)\)-th allowed slot, counted from one.
This slot lies among its options. The ranks increase strictly on comparable
caps, so each part, including its representative, is an antichain. At width
two in \(E\), two incomparable caps can share a slot. Counting cap vertices
would overstate the demand.

Consequently infinitely many slots of \(A\) can be reserved if and only if
\[
               H(n)\le n\quad\text{for all }n\ge0,\qquad
               n-H(n)\longrightarrow+\infty .
\]
Necessity follows by counting reserved slots in each prefix. For sufficiency,
choose strictly increasing positive integers \(m_j\), \(j\ge1\), such that
\(n-H(n)\ge j\) for every \(n\ge m_j\). Reserve the slot with one-based
position \(m_j\). Each prefix still contains at least \(H(n)\) allowed
slots, so the rank assignment applies. Each remaining outside point has
infinitely many available singletons: either it sees infinitely many points
of \(C\setminus A\), or its incomparable set in \(A\) is an infinite convex
subset of \(\omega\), hence a tail. In the latter case it sees infinitely
many reserved slots. Assign one fresh singleton per point. This gives a
spine on the original \(C\).

The condition is exact for retaining an infinite reserve. A particular
outside point may also fit into an occupied part. In the diagonal example
in [FiniteCaps.md](FiniteCaps.md), the outside chain \(X\) is comparable
with every cap and sees only \(A\) on \(C\), so it really does require
infinitely many reserved slots. There \(H(n)=n\) for all \(n\).

## Switching to a cofinal chain in the caps

The following result also applies when every prefix is tight. Assume
\(P\) has width at most three and \(C=D+A\), with \(D\) a possibly empty
chain and \(A\) the terminal selected block. All \(D\)-points are below
all cap points. Each cap is strictly below all but finitely many \(A\)-points
and is incomparable with the remaining ones. Assume these finite initial
segments cover \(A\) and \(A\) is infinite. Thus \(A\) has type \(\omega\).
Assume \(E\) has width at most two and contains an increasing cofinal
sequence \(h_0<h_1<\cdots\) such that each \(h_n\) is incomparable with
only finitely many points **within \(E\)**. For example, \(E\) can be a
chain without a greatest element, or an \(\omega\)-sum of nonempty finite
width-two posets. No local finiteness assumption on \(P\) is required.

**Switch theorem.** Under these assumptions \(P\) has a spine whose
intersection with \(E\) is cofinal in \(E\).

1. Apply the width-two spine theorem to \(E\). For each fixed \(h_n\),
   infinitely many of its spinal parts lie wholly in \(\uparrow_E h_n\).
   Indeed, infinitely many parts meet the tail of the \(h_m\), as the
   \(h_m\) form a chain. A point from such a part outside \(\uparrow_E h_n\)
   must be incomparable with \(h_n\): a point strictly below \(h_n\)
   is comparable with the tail member in its part. Finitely many parts
   can contain one of the finitely many incomparable points. In particular
   the representatives of these parts form a chain cofinal in \(E\).
   [Width-two spine theorem, recalled by Hollom](https://arxiv.org/pdf/2411.16844#page=8)
2. Let \(U=\{y:(\forall e\in E)\ e<y\}\). This is disjoint from \(C\):
   \(D<E\), and every \(a\in A\) is incomparable with some cap. Each
   \(y\in U\) therefore has infinitely many neighbors on \(C\), all in
   \(A\). They form a tail of \(A\). For every finite antichain in \(U\),
   a common point on those tails enlarges the antichain by one. Thus \(U\)
   has width at most two. Choose a spine of \(U\) using the same known
   theorem. Its chain can be concatenated after the cap chain because
   \(E<U\). Retain all of \(D\) as an initial chain of singleton parts.
3. Consider any still unassigned \(x\). If \(x<e\) for some cap, \(x\) is
   outside \(C\), since the only retained subset of \(C\) is \(D\) and
   no point of \(A\) lies below a cap. Nearly all of \(A\) is above \(e\),
   so \(x\) sees infinitely many incomparable singletons in \(D\). Otherwise
   \(x\) lies below no cap, and \(x\notin U\) gives an \(e\parallel x\).
   Every cap at or above \(e\) is incomparable with \(x\). Choose a
   cofinal-sequence element at or above \(e\). Step 1 gives infinitely
   many whole parts incomparable with \(x\). Enumerating the unassigned
   points, add each to a fresh eligible part of \(D\) or \(E\).

In the earlier diagonal example the \(b_n\) themselves serve as the \(h_n\),
and \(U=X\). Thus the theorem applies even when every prefix is tight.
The proof also gives a nonterminal version: if \(C=D+A\) with \(A\) any
remaining selected chain, every cap is below all but finitely many of \(A\)
and is never above a point of \(A\), and the common strict upper bounds
\(U\) have width at most two and are disjoint from \(D\cup E\), the same
steps work. In this version \(U\) can contain points of \(A\); one assumes
its width directly and skips the tail argument in step 2.

## A switch for every finitely satisfiable terminal group of width two

Keep the terminal assumptions \(C=D+A\), \(D<E\), the forward comparisons,
and coverage of all of \(A\) by the finite cap neighborhoods. Keep the
infinite-witness hypothesis on points outside \(C\cup E\). Suppose \(E\)
has width at most two. Replace the condition on the cofinal sequence by
\[
                  \{e\in E:d(e)\le n\}\ \text{is finite for every }n .
\]
**Then \(P\) has a spine.** In particular this holds whenever every
finite set of cap demands can be represented on \(C\). Indeed, finite
satisfiability forces \(H(n)\le n\); a width-two poset of height at most
\(n\) has at most \(2n\) elements, by its height levels. The finiteness
condition can hold even when \(H(n)>n\) at some prefixes.

Every principal ideal of \(E\) is now finite, by monotonicity of \(d\).
If each cap has finite incomparability degree in \(E\), all but finitely
many caps are strictly above any given cap. An increasing sequence
dominating an enumeration of \(E\) is therefore available, and the
preceding cofinal switch theorem applies.

Otherwise choose \(b\in E\) with infinitely many incomparable caps. Let
\(T=\{e\in E:e\parallel b\}\). This is a chain by width two. It has type
\(\omega\), since its principal ideals are finite. Only finitely many of
its members have a deadline in any fixed prefix. Thus each \(a_j\) is
incomparable with all but finitely many members of \(T\).

Let \(U_T=\{y:(\forall t\in T)\ t<y\}\). It contains no cap, by finiteness
of cap principal ideals, and no member of \(A\) or \(D\). Each of its
points therefore sees a tail of \(A\), since it lies above \(D\) and
has infinitely many incomparable points of \(C\). As before \(U_T\)
has width at most two and has a spine.

There are only finitely many caps \(q\notin T\) lying below any member
of \(T\). Each such \(q\) is comparable with \(b\), and \(b\le q<t\)
would contradict \(b\parallel t\); hence \(q<b\). Write \(F\) for these
finitely many caps. Each has only finitely many incomparable members of
\(T\), since it lies below a member of the \(\omega\)-chain. Let
\(J=\bigcup_{q\in F}N_T(q)\). In the finite poset \(F\cup J\), take a
longest chain and partition by height levels; each level meets that chain
once. Append the singleton parts from \(T\setminus J\). The representatives
form a chain, since every point of \(T\setminus J\) is comparable with
the whole finite patch. All patch points lie above \(D\) and below \(U_T\).
Concatenate these representatives with \(D\) and the spine of \(U_T\).

For the remaining points there are two cases. A point below some \(t\)
cannot be a cap, by construction, or a member of \(A\), by the forward
comparisons. Thus it has infinitely many incomparable singletons on \(D\),
because it is below all but finitely many points of \(A\). Any other
remaining point lies below no \(t\) and fails to dominate all of \(T\).
From an incomparable \(t\) onward it is incomparable with the entire
tail of \(T\). Infinitely many of those singleton parts survive the finite
patch. Assign fresh parts in countable order. This proves the claim,
including the later points that lost every original slot on \(A\).

This second construction can use a chain \(T\) that is bounded away from
some caps in the partial order. Its conclusion is existence of a spine;
the cofinality conclusion belongs to the preceding switch theorem.

## Why cap width two alone does not give cofinally many usable parts

Let \(E\) consist of two increasing chains \(p_n,h_n\), \(n\ge0\), with
the only cross-comparisons \(p_n<h_j\) for \(n<j\). The \(h_n\) are cofinal
in \(E\). Any spinal chain cofinal in \(E\) contains some \(h_j\) and
therefore only finitely many of the \(p_n\). Let \(k\) be their number.
Every part wholly in \(\uparrow_E h_0\) must
be a singleton \(h_i\), since this cone is a chain. Of the points
\(p_0,\ldots,p_{m-1}\), at least \(m-k\) need distinct \(h_i\) as
representatives with \(i<m\). Thus at most \(k\) of the first \(m\)
\(h_i\) can have singleton parts, uniformly in \(m\). This defeats
step 1 for **every** cofinal cap spine.

This obstruction occurs at a genuine single cut of exact width three.
Take the blocks in the order
\[
 D,\quad (L_{2n}+p_n),\ (L_{2n+1}+h_n)\quad(n=0,1,\ldots),\quad A,\ X
\]
where \(D,A=(a_j),X\) and every \(L_i\) have type \(\omega\).
Keep the cap order just defined. Put all of \(D\) below \(E\cup A\cup X\), with \(D\) incomparable
with every \(L_i\). Put the \(L_i\) in ordinal sum, below \(A,X\).
Each \(L_i\) is below the caps at origins \(k\ge i\) and incomparable
with the earlier caps. Set \(E<X\), \(p_n<a_j\) for all \(n,j\), and
\(h_n<a_j\) exactly for \(n<j\); all other \(h_n,a_j\) pairs and all
\(A,X\) pairs are incomparable. These relations are transitive: the only
cross-cap comparison is from an earlier \(p\) to a later \(h\), and each
\(p\) and each \(L_i\) already lies below all of \(A\). The chains
\(D+\{h_n\}+X,\ \{p_n\}+A,\ \sum_i L_i\) cover the poset, and
\(\{p_0,h_0,\ell\}\) for \(\ell\in L_2\) attains width three.

After cap deletion, \(C=D+A\) has infinite earlier witnesses for every
omitted point. Each \(a_j\) is incomparable with some cap. The full poset has an
explicit spine \(D+\{h_n\}+X\). Pair \(p_n\) with \(h_n\), pair \(a_j\)
with the \(j\)-th member of \(X\), and pair the points in \(\bigcup_i L_i\)
bijectively with \(D\). Here the later part of the spine represents the
discarded block. Here infinitely many \(p_n\) have deadline zero, so the
finite-sublevel switch theorem does not apply. The next case is an infinite
bounded-deadline sublevel coexisting with unbounded deadlines. Can the
later region supply parts for the discarded block while the two cap chains
represent one another, as \(X\) does here? The general countable width-three
conjecture remains open.

The rank characterization of ascending slot assignments is checked in
[CapRanks.lean](CapRanks.lean). The reserve limit, switch theorems, and
obstruction above are paper proofs.

Checked the companion lemma independently with Lean 4.3.0. The switch theorems are not formalized by that lemma, and no novelty claim is made.
