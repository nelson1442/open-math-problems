# Switching to the high caps when a later point blocks an upper part

The one-bounded-chain theorem in [BoundedCapBlock.md](BoundedCapBlock.md)
extends to both later chains without a condition on their spinal parts.
In fact there is no need to prescribe the later chains. This is a
terminal-cut result with the hypotheses below.

Let \(P\) be countable of width at most three and let \(C=D+A\) be a
chain, where \(A=(a_0<a_1<\cdots)\). Suppose \(E\subseteq P\setminus C\)
is a cap poset of width at most two, all caps are above all of \(D\),
and each cap \(e\) has a finite deadline \(d(e)\). Thus \(a_i\parallel e\)
for \(i<d(e)\) and \(e<a_i\) for \(i\ge d(e)\). Every point outside
\(C\cup E\) must have infinitely many incomparable points of \(C\).
Deadlines are nondecreasing on comparable caps.

**Theorem.** Suppose \(E\) has an infinite bounded-deadline chain ideal
\(B_0\), of any order type, and \(\{e\in E\setminus B_0:d(e)\le n\}\)
is finite for each \(n\). Then \(P\) has a spine. The same conclusion
holds if the bounded ideal is the union of two mutually incomparable
chains, at least one infinite, with uniformly bounded deadlines.

## Preparing the bounded chain

It is enough to find an infinite bounded-deadline cap chain \(B\) with
the following properties. Write \(T=\{e\in E:B<e\}\), where \(B<e\)
means that every member of \(B\) is strictly below \(e\).

1. Every cap outside \(B\cup T\) has infinitely many incomparable
   members of \(B\).
2. Every \(a_i\) that fails to dominate \(B\) has infinitely many
   incomparable members of \(B\).
3. Each deadline sublevel of \(T\) is finite.

For the theorem take the original chain \(B_0\), or one infinite chain
of the bounded ideal in the two-chain case. Call this chosen chain \(L\).
An outside cap from the complement of the ideal is below no point of
\(L\). Its incomparable set in \(L\) is a final segment. Split the
complement into at most two chains using Dilworth. Their deadline sublevels
are finite, so every nonempty subset of either chain has a least point.
Among members with finite incomparable set in \(L\), the least has the
largest such set. Their union over both chains is therefore finite.
Only finitely many \(a_i\) can meet \(L\) in any incomparability.
Adjoin their **finite** incomparable sets to the union. The resulting
finite final segment \(F\) can be removed from \(L\). For \(B=L\setminus F\),
every finite neighborhood considered above has disappeared and every
infinite one remains infinite. Members of \(F\) are above \(B\) and
give only finitely many extra elements of \(T\). If there was a second
bounded chain, its members are all incomparable with all of \(B\).
This proves properties 1–3.

## The switch

Put \(k=\max_{b\in B}d(b)\). Set aside the outside points with infinitely
many incomparable points on \(D\), reserving \(D\)-singletons for them.
Write \(Y\) for the remaining points of \(P\setminus(C\cup E)\).
Every \(y\in Y\) is incomparable with a tail of \(A\): its incomparable
set on \(A\) is infinite and convex in \(\omega\). No \(y\) is below a
cap or an \(a_i\), since then it would be below a tail of \(A\).
In particular \(Y\) has width at most two, because every finite
antichain in \(Y\) can be enlarged by a common tail point of \(A\).
We do not need to choose a two-chain cover of \(Y\).

If every \(y\in Y\) dominates \(B\), use the strict common upper region
of \(B\) in the remaining poset. It consists of \(T\), \(Y\), and
\(A'=\{a_i:i\ge k\}\). Compared with \(A'\) the deadlines in \(T\)
are \(\max(0,d(e)-k)\), with finite sublevels. If \(T\) is infinite,
they are unbounded and cover \(A'\), so the [finite-sublevel terminal
theorem](InfiniteCapCut.md) supplies an upper spine. If \(T\) is finite,
use the [finite-insertion lemma](FiniteCaps.md) on the strong upper
chain \(A'\). Precede the upper spine by \(D+B\). Properties 1 and 2
supply fresh \(B\)-singletons for the omitted caps and initial \(a_i\).

Otherwise fix \(y_*\in Y\) and \(b\in B\) with \(b\not<y_*\). Choose
\(j\ge k\) with \(a_j\parallel y_*\), and set
\[
                       R=\{e\in T:d(e)>j\}.
\]
**The high caps \(R\) form a chain.** Each \(r\in R\) is incomparable
with \(y_*\): the comparison \(r<y_*\) would imply \(b<y_*\), and
\(y_*<r\) would put \(y_*\) below a tail of \(A\). Every \(r\) is also
incomparable with \(a_j\). Two incomparable members of \(R\), together
with \(y_*\) and \(a_j\), would form a four-element antichain.

If \(R\) is finite then \(T\) is finite. The chain \(D+B+A'\) has
infinitely many incomparable representatives for every outsider except
possibly the finite set \(T\cup\{a_i:i<k\}\). For \(Y\) use \(A'\),
and for \(E\setminus(B\cup T)\) use \(B\). Apply finite insertion.

Suppose \(R\) is infinite. It has order type \(\omega\), since each
principal ideal is contained in a finite deadline sublevel, and its
deadlines tend to infinity. Let \(W=\{y\in Y:R<y\}\). Choose a spine
of \(W\) by the known width-two theorem. All of \(W\) is above
\(D+B+R\). [Width-two theorem, recalled by Hollom](https://arxiv.org/pdf/2411.16844#page=8)

Only the finite set \(T\setminus R\) needs attention at the junction.
Each of its points \(q\) is above \(B\), and no \(r\in R\) is below
\(q\) by monotonicity of deadlines. Let \(Q\) consist of those \(q\)
that are below some \(r\). These points are below all of \(W\).
Each has only finitely many incomparable members of \(R\), since
it is below a point of that \(\omega\)-chain. Let \(J\) be the union
of these finite sets. In \(Q\cup J\), take a longest chain and the
partition by height levels. Each level meets that chain once. Keep
\(R\setminus J\) as singleton parts. Its points are comparable with
the whole patch, so the representatives form a chain between \(B\)
and \(W\).

Concatenate \(D+B\), the corrected chain through \(R\), and the spine
of \(W\). The remaining assignments preserve every part of \(W\) and
every finite-patch part.

| Points to assign | Infinitely many eligible singleton parts |
|---|---|
| Outside points set aside initially | Incomparable points of \(D\) |
| Caps outside \(B\cup T\) | Incomparable points of \(B\) |
| \(q\in T\setminus(R\cup Q)\) | All of \(R\setminus J\), since \(q\) is comparable with no \(r\in R\) |
| \(a_i\) | The tail of \(R\setminus J\) with \(d(r)>i\) |
| \(y\in Y\setminus W\) | The tail of \(R\setminus J\) from the first \(r\) not below \(y\); also \(y\) is below no cap |

Use one fresh eligible singleton per point in a countable enumeration.
This proves the theorem. The choice of a later point missing \(B\)
is what forces a new supply of representatives in the cap region.

## An upper partition where changing the descending sequence cannot help

Take \(B=\{b_0>b_1>\cdots\}\), \(H=\{h_0<h_1<\cdots\}\), \(B<H\),
and \(A=(a_j)_{j\ge0}\), with \(B<A\) and \(h_i<a_j\) precisely for
\(i<j\); otherwise \(h_i\parallel a_j\). The two later chains are
\(X=\{x_0>x_1>\cdots\}\) and \(Z=\{z_0>z_1>\cdots\}\), both wholly
incomparable with \(A\). Set
\[
 b_j<x_i\ \Longleftrightarrow\ j>i,\qquad
 x_j<z_i\ \Longleftrightarrow\ j>i,\qquad B\cup H<Z,\qquad H\parallel X.
\]
Unlisted cross-comparisons are absent. Take an initial \(\omega\)-chain
\(D\), then the cap origins \(B,H\) in order \(\omega^*+\omega\),
then \(A\), then the later region. Each cap origin has an \(\omega\)-core
\(L_i\) below its cap. Put these cores in ordinal sum, below \(A,X,Z\)
and below precisely the caps at their own or later origins. Put \(D\)
below all caps and \(A,X,Z\), and incomparable with the cores.
The incidence rules are transitive: the \(B\)-predecessors of each
\(x_i\) are a down-set, the \(X\)-predecessors of each \(z_i\) are a
down-set, and every \(b\) is already below every \(z\).
The chains \(D+B+H+Z,\ (\sum L_i)+A,\ X\) cover this poset.
The antichain \(a_0,h_0,x_0\) attains width three.

Only the \(x_i\) have unbounded finite neighborhoods on \(B\); those of
the \(z_i\) are empty. Every descending sequence with these neighborhood
sizes unbounded passes through a subsequence of \(x_i\) with unbounded
indices. Its generated upper region is all of \(X\cup Z\). If a spinal
partition of that region had infinitely many whole parts below every
chosen term, its spine would contain some \(x_i\), since every part
below \(x_i\) is a singleton \(x_j\). Its representatives can then
include only finitely many \(z_j\), say \(s\), since \(x_i\) is comparable
with only finitely many \(z_j\). Among \(z_0,\ldots,z_{m-1}\), at least
\(m-s\) must use distinct representatives from \(x_0,\ldots,x_{m-1}\):
\(z_i\parallel x_j\) requires \(j\le i\). Thus at most \(s\) of those
first \(m\) points of \(X\) can be singleton parts, uniformly in \(m\).
No such upper partition exists for any admissible descending sequence.

The entire poset has the spine \(D+B+H+Z\). Pair \(x_n\) with \(h_n\),
pair \(a_n\) with \(z_n\), match the countably many core points
bijectively to \(D\), and keep \(B\) as singletons. The low cap
deadlines equal zero and \(d(h_n)=n+1\). Deleting the caps leaves the
core chain \(D+A\) with actual infinite earlier witnesses.

There is also a realization in which **every later core block has no
greatest element**. Enlarge \(Z\) to the single chain \(Z'\) obtained
by replacing \(z_i\) by \(z_i+U_i+V_i\), where \(U_i,V_i\) each have
type \(\omega\). For \(u\in U_i\), put \(x_j<u\) exactly if \(j>i\);
for \(v\in V_i\), put \(x_j<v\) exactly if \(j\ge i\). Other such pairs
are incomparable. Give the added points the same relations to \(D\),
the cores at cap origins, \(B,H,A\) as the old \(z_i\). The points of
\(Z'\) above each \(x_j\) form a final segment, nested in the required
order along \(X\), so this still defines a poset. In the later region
use stages \(i\) in reverse natural order; within stage \(i\) the two
original chain blocks are \(z_i+U_i\) followed by \(x_i+V_i\). Both
have no greatest element and all cross-block comparisons point forward.
The three-chain cover and the alternative spine above use \(Z'\) in
place of \(Z\), keeping all added spine points as singletons. The
counting obstruction survives: no added point lies below an \(x_i\),
and every added point is comparable with every \(z_n\). Thus none
supplies an extra representative for the \(z_n\).

## Scope and verification

The three-forward-chain lemma in [BoundedCapBlock.md](BoundedCapBlock.md)
still requires a well-ordered middle chain; its outer two chains have
arbitrary order type. The proof here uses the four-element-antichain
argument directly. Neither result supplies the terminal decomposition for
an arbitrary width-three poset. Even within the terminal setting a bounded
width-two ideal with cross-comparisons between its two lanes may fail to
supply a chain satisfying properties 1–3. The next discriminator is
whether such an ideal always permits that preparation or a spinal
partition with the whole upper parts needed in the earlier reduction.
The general countable width-three conjecture remains open.

[TwoLaterChains.lean](TwoLaterChains.lean) proves that a missing bounded
point forces the high caps to be comparable, and that an omitted borrower
has a full incomparable tail on an increasing sequence. The global
patching argument and the obstruction are paper proofs.

The companion lemmas were independently checked with Lean 4.3.0. The terminal-case theorem as a whole is not formalized here, and no novelty claim is made.
