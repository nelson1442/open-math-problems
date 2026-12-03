# A single cap group before an arbitrary remaining chain

**Theorem.** Let \(P\) be countable of width at most three, and let
\(D+S\) be a chain. The poset \(E\subseteq P\setminus(D\cup S)\) of
designated caps has width at most two. Each cap dominates \(D\), is
incomparable with a finite initial segment of \(S\), and is strictly
below every other member of \(S\). All points outside \(D\cup S\cup E\)
have infinitely many incomparable points on \(D+S\). Then \(P\) has
a spine. The order type of the countable chain \(S\) is arbitrary.

In the nonterminal application \(S=A+B\), the initial cap deadlines
are on \(A\) and **every cap is below every point of \(B\)**. Outside
points may have all their witnesses on \(B\). The upper region after
the first switch can have width three. The proof bounds the width of
the new caps inside that region instead.

A spine here is a chain meeting every part of an antichain partition.
A spinal partition of an ideal is *cofinally supplied* if every principal
upper cone in the ideal contains infinitely many whole parts.

## Audit of the countable terminal construction

We use the [alternating-pivot lemma](AlternatingPivots.md). For any
countable directed width-two ideal \(J_0\) without a greatest element,
either \(J_0\) has cofinal supply, or a proper directed subideal \(J_1\),
unbounded in \(J_0\), does. Here are the coverage and cofinality checks
in its infinite case.

For its descending ideals \(J_i\), write \(L_i=J_i\setminus J_{i+1}\).
Every \(x\in J_0\) that belongs to no strip belongs to all the \(J_i\),
by induction. Distinct strips are disjoint by nesting. Thus the residual
intersection and the strips form a partition, even when the intersection
is nonempty. The two-step separation proved there places the entire
intersection strictly below each selected even strip. Its own width-two
spine therefore concatenates with the even strips, and its parts receive
no extra points. For each \(x\in L_{2i+1}\) some point of the next ideal
is not below \(x\), because that ideal is unbounded in its parent.
The cofinal cone chain in \(L_{2i+2}\) reaches that point and has no
greatest element. Its resulting tail is wholly incomparable with \(x\):
no point of the inner ideal is above \(x\). Countability supplies a
fresh singleton on that tail. The pools for different odd strips are
disjoint. In particular all of the cofinal cone chain in \(L_0\) stays
singleton. Above any prescribed point it still has infinitely many
members. This verifies cofinal supply as well as coverage. At a finite
stopping depth the same two-step construction runs back to \(J_0\)
or \(J_1\) according to parity, using the actual inner parts.

## The finite-prefix case

We need the following consequence of the alternating-pivot lemma:
**a countable width-two poset \(E\) with a finite chain \(F\) adjoined
has a spine if no point of \(F\) is below a point of \(E\).** No other
cross-comparisons are prescribed.

Call a poset co-well-founded if it has no infinite strictly increasing
sequence. A countable finite-width co-well-founded poset has a spine
by Hollom's theorem on vacillating FAC posets: the forbidden order
and its reverse each contain an infinite increasing and an infinite
decreasing sequence. [Hollom, Definition 1.10 and Theorem 1.11](https://arxiv.org/pdf/2607.02500#page=7)

First consider an arbitrary chain \(L\) together with an upper
co-well-founded finite-width set \(M\), where no member of \(M\)
is below a member of \(L\). Let \(L^+\) consist of the \(l\) whose
principal upper cone in \(L\) is co-well-founded. This is a
co-well-founded final segment; an increasing sequence there would
already be an increasing sequence above its first term. The
complement \(L^-\), if nonempty, has no greatest element, since such
an element together with its co-well-founded final segment would
itself have co-well-founded upper cone. Keep \(L^-\) as singletons.
The region consisting of \(L^+\) and the members of \(M\) above all
of \(L^-\) is co-well-founded: it is a union of two co-well-founded
sets. Take a spine there. Each remaining member of \(M\) is incomparable
with a nonempty final segment of \(L^-\), which is infinite. Assign
fresh singletons there. This also covers \(L^-=\varnothing\).

For the finite-prefix assertion let \(T=\{e\in E:\uparrow_E e
\text{ is co-well-founded}\}\). This is an upper set and is itself
co-well-founded. Its complement \(R\) is a lower set with no maximal
element: any \(x\in R\) has an infinite increasing sequence above it,
whose members remain in \(R\). If \(R\) is empty, \(E\cup F\) is
co-well-founded and we are done. Otherwise \(R\) has an increasing
sequence unbounded in \(R\). Indeed cover \(R\) by two chains. If
each were bounded in \(R\), their finitely many bounds would be a
finite cofinal set and yield a maximal element. Choose a cofinal
increasing sequence in an unbounded covering chain.

Its downward closure \(J_0\) is an ideal in \(E\). The set
\(R\setminus J_0\) is a chain: two points outside \(J_0\) are both
incomparable with some sufficiently late sequence member, by
unboundedness and downward closure. Apply the alternating-pivot lemma
to obtain a cofinally supplied \(J=J_0\) or \(J_1\). In the strict common
upper region \(W\) of \(J\) inside \(E\cup F\), the part \(W\cap R\)
is a chain. For \(J_0\) this part is empty; for \(J_1\) it is outside
\(J_0\) by unboundedness in the parent. The other part of \(W\) is
in \(T\cup F\), co-well-founded and with no comparison backward into
\(R\). The preceding chain argument gives a spine in \(W\).
Concatenate with the spine of \(J\). Any remaining point lies below
no member of \(J\), by the ideal and forward hypotheses, and misses
some member. Thus it is incomparable with a whole upper cone of \(J\)
and can be assigned a fresh part there. This proves the assertion.

## A round of the nonterminal construction

Initially retain \(D\) and give every outside point having infinitely
many incomparable members of \(D\) a fresh \(D\)-singleton. Remove
these parts. All surviving ordinary points (outside \(E\cup S\)) have
infinitely many incomparable members of \(S\). The first round selects
representatives from \(E\cup S\) or above a cap; all are above \(D\).

At any round use the current chain \(S\), a cap set \(E\) of width
at most two with finite initial incomparable sets and all other
comparisons into \(S\) forward, and ordinary points with infinitely
many incomparable members of \(S\). In particular **no ordinary
point is below a cap**, since it would then be below all but finitely
many points of \(S\).

Let \(A=\bigcup_{e\in E}N_S(e)\), where \(N_S(e)=\{s:s\parallel e\}\).
If \(A\) is finite, apply the finite-prefix assertion to \(E\cup A\).
All of \(S\setminus A\) lies above it, so append that chain as singletons.
Every ordinary point has infinitely many incomparable choices among
these singletons. This finishes the construction, including when
\(E\) or \(S\) is empty.

Otherwise \(A\) is an initial segment of type \(\omega\): it is infinite
and each of its elements has finitely many predecessors. Put \(B=S\setminus A\)
and \(d(e)=|N_S(e)|\). These deadlines are monotone and unbounded.
Take an increasing sequence of caps of unbounded deadline, available
from a two-chain cover, and its generated ideal \(J_0\). The complement
\(E\setminus J_0\) is a chain, since any two of its points are both
incomparable with a cap of larger deadline in \(J_0\). As in the terminal
proof, obtain a cofinally supplied \(J=J_0\) or \(J_1\).

Take its spine and pass to its strict common upper region \(W\). All
points outside \(J\cup W\) can be assigned to distinct eligible **whole**
parts of \(J\): none is below a member of \(J\), and each misses a
member and thus its whole upper cone. The surviving selected chain and
caps can now be read off.

* If \(d\) is unbounded on \(J\), no cap survives in \(W\), and the
  surviving old chain is precisely \(B\). Continue on \(W\).
* Otherwise \(J=J_1\). Let \(k=\max d[J]\). The surviving old chain
  is \(S'=S\setminus\{a_0,\ldots,a_{k-1}\}\), and the surviving caps
  \(K=E\cap W\) form a chain outside \(J_0\). Every surviving ordinary
  point retains infinitely many witnesses on \(S'\). If the shifted
  deadlines of \(K\) on \(S'\) are bounded, finish on \(W\) by the
  finite-prefix argument. If they are unbounded, take \(K\) as
  singleton parts and continue in its strict common upper region
  inside \(W\). Each omitted point is incomparable with a tail of \(K\),
  which is infinite since \(K\) has no greatest element. Assign fresh
  \(K\)-singletons. Again the surviving old chain is precisely \(B\),
  and no cap from this round survives.

In either continuing case every survivor is below **no point of the
consumed \(A\)**. In the first case, each \(a_i\) has an incomparable
cap in \(J\), and survivors dominate the whole ideal. In the second,
the same argument uses the unbounded shifted deadlines on \(K\) for
the surviving part of \(A\); it then also excludes lying below an
earlier consumed \(a_i\). Every selected representative is strictly
below every survivor. Removed parts are complete and are never reused.

## Why the next cap set has width two

At a positive successor or limit stage let \(S_*\) be the remaining
final segment of the **original** chain (after \(D\) was removed),
and \(G\) the consumed initial segment. At a limit take intersections
of both the remaining posets and their chains. The construction gives
these two facts:

1. Every surviving point outside \(S_*\) was an original ordinary
   point, since the original caps disappeared in the first continuing
   round and no consumed chain point survives.
2. No survivor lies below any point of \(G\). Each such comparison was
   excluded in the round that consumed that point.

Declare a survivor \(x\notin S_*\) a new cap precisely when
\(N_{S_*}(x)\) is finite. It had infinitely many witnesses on the
original chain, so some \(g_x\in G\) is incomparable with it. No
remaining \(s\) can be below \(x\), since \(g_x<s\). Consequently the
incomparable set on \(S_*\) is a finite initial segment and all other
members of \(S_*\) lie above \(x\).

For any three new caps take the greatest of their three witnesses
\(g_x\) in \(G\). It is incomparable with all three: it cannot be
below one of them, by transitivity from that one's witness, and none
can be below it by fact 2. Thus three mutually incomparable new caps
would give an antichain of four. The new caps have width at most two.
All other surviving outside points have infinitely many witnesses
on \(S_*\) by their definition. This verifies the entire round
invariant, even when \(S_*=\varnothing\) or the consumed initial
segment has no last point.

Each continuing round consumes a distinct nonempty initial
\(\omega\)-segment of a countable chain. Consequently the recursion
terminates before \(\omega_1\). A point absent at a limit was already
absent at an earlier stage, by intersection. Every point is therefore
assigned exactly once by a continuing round or the finishing round.
Representatives from earlier rounds lie below all later ones, so their
union is the required spine.

## A width-three example with overlapping lower and upper regions

Use increasing \(\omega\)-chains \(E=(e_i), A=(a_i), F=(f_i), B=(b_i)\),
and \(X=(x_i)\). Put \(A<B\), \(E<F,B,X\), \(A<X\), and set
\[
 e_i<a_j\ \Longleftrightarrow\ i<j,\qquad
 f_i<b_j\ \Longleftrightarrow\ i<j .
\]
All unlisted cross-comparisons are absent. In particular \(A\parallel F\)
and \(X\parallel B\cup F\). The three chains \(E+F,A+B,X\) cover this
transitive poset. The triple \(f_0,b_0,x_0\) attains width three.
Relative to \(A+B\), only \(E\) are original caps. Each \(f_i\) has
infinitely many witnesses on \(A\) but only the first \(i+1\) on \(B\);
each \(x_i\) has all its witnesses on \(B\).

After the switch through \(E\), the strict upper region \(F\cup B\cup X\)
still has width three. Its new caps are exactly \(F\). The full spine
\(E+F\) has pairs \(\{e_i,a_i\}\) and triples \(\{f_i,b_i,x_i\}\).
The upper triples use none of the lower pairs. For an original chain-block
realization take a first \(\omega\)-chain \(D\), then blocks \(L_i+e_i\)
with \(L_i\) copies of \(\omega\), followed by \(A,F,B,X\). Put the
\(L_i\) in ordinal sum, below \(A,F,B,X\) and exactly the caps of
their own or later origin. Put \(D\) below the caps and \(A,F,B,X\),
and incomparable with the \(L_i\). The three covering chains become
\(D+E+F,A+B,(\sum_i L_i)+X\). Match the core points bijectively to
\(D\) in the displayed partition.

There is also a nonempty residual after genuinely many rounds. Let the
old chain consist of \(\omega\)-blocks \(A_i=(a_{i,n})_{n<\omega}\)
for \(i\le\omega\), ordered in ordinal sum. Make a second chain from
blocks \(E_i=(e_{i,n})_{n<\omega}\) in the same order, and put
\(e_{i,n}<a_{j,m}\) exactly when \((i,n)<(j,m)\) lexicographically;
otherwise they are incomparable. Add a chain \(X=(x_n)\) above all
points at finite stages and incomparable with \(A_\omega\cup E_\omega\).
The three displayed chains cover the poset, and
\(\{e_{\omega,0},a_{\omega,0},x_0\}\) attains width three.
Originally only \(E_0\) comprises caps. Switching through \(E_i\) at
each finite stage leaves exactly the later blocks and \(X\). The limit
residual is \(E_\omega\cup A_\omega\cup X\). Its caps \(E_\omega\)
are incomparable with every consumed \(A_i\), while \(X\) sees only
the surviving \(A_\omega\) on the old chain. The spine consisting of
the second chain has diagonal pairs at finite stages and the diagonal
triples with \(x_n\) at the last stage.

The next interface is an initially pre-existing cap group at another
selected cut. Such caps may already have only finitely many witnesses
on the whole original chain and may have selected points below them.
The common consumed-prefix witness proved above is then unavailable.
The general countable width-three conjecture remains open.

[NonterminalCut.lean](NonterminalCut.lean) checks the residual-intersection
coverage and strip uniqueness, the comparison of the residual intersection
with selected strips, and the common-witness width and orientation
lemmas for both successor and limit stages. The two recursive constructions
and the full nonterminal theorem remain paper proofs.
