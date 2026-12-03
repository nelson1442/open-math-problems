# Alternating pivots solve the single terminal cut with unbounded deadlines

**Theorem.** Let \(P\) be a countable poset of width at most three.
Let \(C=D+A\) be a chain with \(A=(a_0<a_1<\cdots)\) of type \(\omega\).
Suppose \(E\subseteq P\setminus C\) has width at most two and every
member of \(E\) is above all of \(D\). Each \(e\in E\) has a finite
deadline \(d(e)\): it is incomparable with \(a_i\) for \(i<d(e)\)
and strictly below \(a_i\) for \(i\ge d(e)\). Assume the deadlines
are unbounded in \(\mathbb N\). Every point outside \(C\cup E\) must
have infinitely many incomparable points on \(C\). Then \(P\) has a
spine, a chain meeting every part of a partition into antichains.

There is no restriction on bounded deadline sublevels, on cross-comparisons
inside those sublevels, or on the number of later chains. The result
assumes the specified terminal decomposition.

## A width-two lemma

Call a spinal partition of a poset \(J\) *cofinally supplied* if for
every \(u\in J\) infinitely many of its parts are wholly contained in
\(\uparrow_J u\). Write \(\downarrow Z\) for the downward closure of
a set \(Z\), including \(Z\). All ideals below are downward closed;
directedness is an additional condition.

Let \(J_0\) be countable, directed, of width at most two, and without
a greatest element. Either \(J_0\) has a cofinally supplied partition
or it has a proper directed ideal \(J_1\), unbounded in \(J_0\), that
has one. Here unbounded means that **no one element** of \(J_0\) is
above all of \(J_1\). The following proof specifies \(J_1\).

### One pivot and then two

Say \(J\) is pure if for every \(p\in J\) some \(t\ge p\) bounds
\(J\setminus\uparrow_J p\). In a directed poset without a greatest
element this is equivalent to every proper initial segment being strictly
bounded above. If \(J\) is pure, take any spinal partition of \(J\),
using the known width-two theorem. An infinite strictly increasing
sequence above \(t\) meets distinct parts. All members of those parts
are above or equal to \(p\), since a point outside that cone is at most
\(t\). This proves cofinal supply.
[Assous and Pouzet, Definition 21](https://arxiv.org/pdf/1712.09442) ·
[Width-two spine theorem, recalled by Hollom](https://arxiv.org/pdf/2411.16844#page=8)

At a nonpure stage \(J_i\), take \(p_i\) witnessing failure of the
displayed bound and put
\[
 T_i=\uparrow_{J_i}p_i,\qquad Z_i=\{z\in J_i:z\parallel p_i\},
 \qquad J_{i+1}=\downarrow_{J_i} Z_i,\qquad S_i=J_i\setminus J_{i+1}.
\]
The cone \(T_i\) is a cofinal chain. Indeed, if two of its points were
incomparable, their common upper bound would bound every point outside
the cone: such a point must be comparable with at least one of the two,
and can only be below it. Cofinality follows from directedness.
Also \(Z_i\) is a chain, by width two. It is unbounded in \(J_i\):
a bound on \(Z_i\), together with \(p_i\), would bound the cone
complement. Thus \(J_{i+1}\) is a proper directed ideal without a
greatest element. If it too is nonpure, we can and do choose
\(p_{i+1}\in Z_i\). This is possible because \(Z_i\) is cofinal in
\(J_{i+1}\) and failure persists when the pivot is increased.

Three facts govern the allocation.

1. **The strip \(S_i\) is a chain and contains \(T_i\).** No point above
   \(p_i\) is below a member of \(Z_i\). A member \(s\in S_i\setminus T_i\)
   is strictly below \(p_i\) and incomparable with all of \(Z_i\): a
   comparison \(s\le z\) puts it in \(J_{i+1}\), and \(z\le s\) puts
   \(z\) below \(p_i\). All such \(s\) are on one chain by width two
   using any fixed \(z\in Z_i\), and are below \(T_i\).
2. **Every point of \(J_{i+2}\) is strictly below every point of \(S_i\).**
   It suffices to check \(w\in Z_{i+1}\). Since \(w\in J_{i+1}\), it
   cannot be above \(p_i\). If \(w\parallel p_i\), then \(w\in Z_i\)
   would be comparable with \(p_{i+1}\in Z_i\). Thus \(w<p_i\).
   For \(s\in S_i\setminus T_i\), both \(s,w\) are incomparable with
   \(p_{i+1}\), so they are comparable. The direction \(s\le w\) is
   excluded by the ideal \(J_{i+1}\). This gives \(w<s\) as required.
3. **Each \(s\in S_i\) can borrow from the next inner region.** It is
   below no point of \(J_{i+1}\), and unboundedness gives some
   \(u\in J_{i+1}\) not below \(s\). Every member of
   \(\uparrow_{J_{i+1}}u\) is incomparable with \(s\). If \(J_{i+1}\)
   has a cofinally supplied partition, this gives infinitely many whole
   eligible parts. If another pivot is taken there, a tail of its
   cofinal chain \(T_{i+1}\subseteq S_{i+1}\) gives infinitely many
   genuine incomparable singleton candidates instead.

### Alternating the allocations

If \(J_{i+2}\) has a cofinally supplied spinal partition, so does \(J_i\).
Keep the spine of \(J_{i+2}\), followed by all of \(S_i\) as singletons.
Fact 2 gives comparability across that join. Give each point of
\(S_{i+1}\) a distinct eligible **whole** part of \(J_{i+2}\), using
fact 3 and countability. The untouched singleton chain \(T_i\subseteq S_i\)
is cofinal in \(J_i\) and has no greatest element. It supplies the new
cofinal parts. Thus an inner row already enlarged at an earlier stage
can be used only when every member is incomparable with its new borrower.
In this construction one can always use fresh singleton rows from the
outermost strip of a previously lifted partition.

If the first pure stage occurs at finite depth \(n\), this two-step
implication yields cofinal supply in \(J_0\) for even \(n\) and in
\(J_1\) for odd \(n\).

If no pure stage occurs, take \(J_\infty=\bigcap_{i<\omega}J_i\).
Use any width-two spine there, allowing the empty case. Select also
the whole strips \(S_0,S_2,S_4,\ldots\). They are pairwise ordered by
fact 2, and \(J_\infty\) lies below all of them. Every odd strip
\(S_{2k+1}\) uses distinct singleton representatives in \(S_{2k+2}\)
by fact 3. Different odd strips use disjoint pools. No assignment
touches \(S_0\) or a row of \(J_\infty\). Every point belongs either
to \(J_\infty\) or to exactly one strip, and \(T_0\) remains a cofinal
chain of singletons. This proves the width-two lemma, also for an
infinite sequence of unsuccessful local pivots.

## Returning to the terminal cut

The function \(d\) is nondecreasing on comparable caps. Cover \(E\)
by two chains; one has unbounded deadlines. Choose an increasing
sequence there with deadlines tending to infinity and let \(J_0\)
be its downward closure in \(E\). This is a directed ideal without a
greatest element. The complement **\(E\setminus J_0\) is a chain**.
For any two of its members \(b,c\), choose a cap \(r\in J_0\) of
deadline greater than both. Neither can be below \(r\) by downward
closure; neither can be above \(r\) by monotonicity. Two incomparable
choices \(b,c\) would therefore make a triple with \(r\) in \(E\).

Apply the width-two lemma. Let \(J\) be the resulting cofinally supplied
ideal, either \(J_0\) or \(J_1\), and write \(W=\{y:J<y\}\) for its
strict common upper region in \(P\). Once \(W\) has a spine, concatenate
\(D\), the spine of \(J\), and the spine of \(W\). Remaining points
below a member of \(J\) are outside \(C\cup E\), since \(J\) is an
ideal of caps and no \(a_i\) is below a cap. They are below a tail of
\(A\), so they have infinitely many incomparable \(D\)-singletons.
Any other remaining \(x\) lies below no member of \(J\) and fails to
dominate some \(u\in J\); all of \(\uparrow_J u\) is incomparable with
\(x\). Assign these points distinct fresh eligible parts in countable
order. This argument uses cofinal supply for the partition as actually
assembled, including the members already attached inside \(J\).

If deadlines on \(J\) are unbounded, \(W\) contains no cap or member
of \(C\). Every \(w\in W\) is above \(D\) and incomparable with a
tail of \(A\), since its incomparable set there is infinite and convex.
Any finite antichain in \(W\) can be enlarged by a common tail point,
so \(W\) has width at most two. The width-two spine theorem applies.

Otherwise \(J=J_1\) and its deadlines have a finite maximum \(k\).
Here \(W\cap A=A'=\{a_i:i\ge k\}\). No cap of \(J_0\) can belong to
\(W\), because \(J_1\) is unbounded in \(J_0\). Consequently
\(K=E\cap W\subseteq E\setminus J_0\) is **one chain**. Every other
member of \(W\) is above \(D\) and has infinitely many incomparable
points on \(A'\). The deadlines of \(K\) on \(A'\) are
\(\max(0,d(e)-k)\).

* If these residual deadlines are bounded by \(m\), split \(A'\) into
  its first \(m\) points and the remaining tail. The union of \(K\)
  with this finite prefix has width at most two. Take a spine there and
  follow it by the remaining tail, all of which is strictly above that
  subposet. The other points of \(W\) take fresh incomparable singletons
  on the tail. This includes \(K=\varnothing\) with \(m=0\).
* If the residual deadlines are unbounded, \(K\) has no greatest
  element. Use it as a chain of singleton parts and take a spine in
  its strict common upper bounds **within \(W\)**. Those bounds contain
  no member of \(A'\) and each has an infinite terminal interval of
  incomparable points on \(A'\), so their width is at most two. Every
  remaining point of \(W\) is below no cap of \(K\): this is given
  for \(A'\), and a point below a cap cannot see infinitely many
  incomparabilities on \(A'\). Such a point misses some member of
  \(K\) and hence the whole final segment from there. Assign it a fresh
  incomparable \(K\)-singleton.

This completes the terminal theorem. In the specific case where every
ideal generated by an increasing sequence of unbounded deadlines lacks
cofinal supply (as in the earlier allocation test), the successful ideal must be \(J_1\) with
bounded deadlines: otherwise its cofinal blocker chain would generate
another successful high ideal. The finite stopping depth is odd. Thus
the bounded-side switch and the residual chain handle precisely that case.

## Checks and boundary of the result

On the saturated ladder from [CrossedIdeal.md](CrossedIdeal.md), take
the crossing chains \(p_n,t_n\) with \(p_i<t_j\) exactly for \(i<j\)
and make \(t_n\) high. At pivot \(t_0\), the blocker chain is all of
the \(p_n\). Its ideal, including any ordinal prefix \(Q\), is pure
and has the \(p_n\) as cofinal singleton parts after choosing a spine
in \(Q\). The outer \(t_n\) can use distinct \(p_n\) and cannot
use up any slot of the old terminal chain. In the previously exhibited
obstruction with two later chains, the high-generated cap ideal is
already pure, so it never requests the impossible parts below the
descending later sequence. [TwoLaterChains.md](TwoLaterChains.md)

An actual nonterminating pivot sequence is obtained from increasing
\(\omega\)-chains \(B_i=(b_{i,n})_{n\ge0}\), \(i\ge0\). Place \(B_j\)
wholly below \(B_i\) for \(j\ge i+2\); between neighbors put
\(b_{i+1,n}<b_{i,m}\) exactly for \(n<m\), with the remaining pairs
incomparable. Put a two-point antichain below all these chains. The even
and odd layers, each with one bottom point, give a two-chain cover.
Give \(b_{0,n}\) deadline \(n+1\) and all other caps deadline zero.
In the ideal generated by \(B_i\), the pivot \(b_{i,0}\) has precisely
\(B_{i+1}\) as its incomparable points. Their ideal is unbounded in
the parent, so every one of these stages really is nonpure. The
intersection is the bottom antichain. Keep the even layers and represent
\(b_{2i+1,n}\) by \(b_{2i+2,n}\), using the bottom antichain as a
single part. This leaves every \(b_{0,n}\) a singleton. For an
exact-width-three realization take the old terminal chain \(A\) with
the prescribed cap comparisons and a further increasing chain \(X\)
above all inner layers and the bottom points, incomparable with
\(B_0\cup A\). The even layers, the odd layers followed by \(A\), and
\(X\) give a three-chain cover after allocating the two bottom points.
The triple \(\{b_{0,n},a_n,x_n\}\) attains width three and can serve
as a spinal part for each \(n\).

A nonterminal cut has a different upper-region problem. For example,
take an increasing chain of caps \(e_n\) with \(d(e_n)=n+1\) on \(A\).
Above all of \(E\cup A\) place three mutually incomparable
\(\omega\)-chains \(X,U,V\). The old selected chain is \(A+X\). Outside
points in \(U,V\) see infinitely many witnesses on \(X\), and none
on \(A\). The strict common upper region of \(E\) has width three.
The example has a spine \(E+X\), with pairs \(\{e_n,a_n\}\) and
triples \(\{x_n,u_n,v_n\}\). Thus the terminal width drop cannot be
reused unchanged after another selected block. The general countable
width-three conjecture remains open.

[AlternatingPivots.lean](AlternatingPivots.lean) checks the strip-chain
lemma, strict comparison across two pivots, the one-chain exterior
of a high ideal, and the two-step row join given an injective assignment
to eligible whole parts. The countable construction and the terminal
theorem are paper proofs.

The supporting Lean lemmas were independently checked with Lean 4.3.0. The full terminal theorem is a paper proof, and the general conjecture remains open. No novelty claim is made.
