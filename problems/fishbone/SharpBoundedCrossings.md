# A sharp crossing bound for a prescribed chain of reversed blocks

Partial result · 3 December 2026. This does not resolve the width-three fishbone conjecture.

## Statement

Write $L=\bigoplus_{n<\omega}\omega^*$. Within block $n$, depth $0$ is the greatest label $m_n$, and larger natural depths are smaller in the order. The prescribed chain $C=(c_s)_{s\in L}$ has this label order. A represented partition has one antichain row per label $s$, with $c_s$ in that row. The window of an off-chain point is the set of labels whose representatives are incomparable with it. A window is convex by transitivity.

Let $P$ be a countable poset of width at most three with the following disjoint sets of points, exhausting $P$.

1. The prescribed representatives $C$.
2. Two chains $(a_s)_{s\in L}$ and $(b_s)_{s\in L}$, both ordered by label. The ordinary packet at $s$ consists of $a_s,b_s$, which are incomparable. For an owner of label $s$ in block $n$, its window starts at $s$, contains the whole interval $[s,m_n]$, and lies in blocks $n,n+1$. The two owners may have different windows. If a window enters the next block, it contains every sufficiently deep site of that block. Other cross-chain comparisons are those of the actual poset.
3. In each block $n$, a finite chain $H_n$ of extra demands, each with window exactly block $n$.

A crossing of cut $n$ means one ordinary owner of block $n$ placed in a row of block $n+1$. Count both owner chains together, and put $d_n=\sum_{i=0}^n|H_i|$.

**Theorem.** If $C$ supports a represented partition, then it supports one with at most $2d_n$ crossings of every cut $n$ simultaneously. In fact it suffices that every finite initial sequence of blocks admit a represented partition with its last cut open: only owners of its last block having a site in the next block may be deferred. The coefficient two is attained at every cut of the example below. The chain and the window assumptions are part of the theorem; it does not select a spine for an arbitrary width-three order.

## One height reduction on two chains

Height here counts elements in a longest finite chain, with empty height zero. Suppose $T$ is a finite union of two disjoint chains and deleting $Y\subseteq T$ reduces its height. Some subset of $Y$ of size at most two already reduces its height.

Form the bipartite incomparability graph on the two chains. A chain of maximum size avoiding $Y$ exists exactly when a minimum vertex cover contains $Y$, by complementation. Fix a maximum matching. By the finite König theorem, a minimum cover chooses exactly one endpoint from each matched edge and uses no unmatched vertex. Let $x_i$ mean that the left endpoint of matching edge $i$ is chosen. A graph edge from left endpoint $i$ to right endpoint $j$ imposes $x_j\Rightarrow x_i$. Edges incident to unmatched vertices force the matched endpoint. No edge joins two unmatched vertices.

A request to include an unmatched vertex is impossible by itself. All other requests from $Y$ force individual truth values. Implications and forced values are inconsistent exactly when a forced true variable reaches a forced false one, allowing a path of length zero. Otherwise set precisely the variables reachable from the forced true variables to true. The original cover constraints are consistent, so at most two of the added requests witness inconsistency. Deleting those owners meets every maximum chain, as required.

## Compressing one cut

Work through cut $n$ of a feasible placement and put $d=d_n$. A finite top section consists of depths $0,\ldots,k-1$ in one block. Select top sections in blocks $0,\ldots,n$, initially large enough to include all rows of their extra demands. In forward order, also include every landing in the next block of the finitely many owners whose labels have been selected. Only landings through block $n$ are included. Same-block moves go upward and hence stay inside their section. Make the terminal section nonempty and of size at least $d$; enlarging it causes no backward dependency. Write $L_0$ for the total number of earlier selected labels and $N$ for the number of terminal selected labels.

Use the finite induced order on all selected representatives, both owners of each selected label, and all extra demands through block $n$. Let $Y$ consist exactly of selected terminal owners originally sent across cut $n$, or deferred there at an open boundary. After deleting $Y$, restriction of the original placement gives $L_0+N$ represented rows. In making this restriction, discard even an arrival sitting in a selected row if its *source label* was unselected. The destination of each retained point is in the section by construction. The discarded owners are accounted for when the full blocks are restored below.

For $1\le j\le d$, let $U_j$ consist of those selected terminal owners strictly above a chain of $L_0+j$ points from the earlier selected representatives and owners together with **all** extra demands through block $n$. Set $U_0$ equal to all selected terminal owners. Shortening the preceding chain gives $U_j\subseteq U_{j-1}$. The original deletion satisfies
$$
\operatorname{ht}(U_j\setminus Y)\le N-j.
$$
Indeed, prepend the witnessing chain for the least member of a nonempty surviving chain. The result fits in $L_0+N$ rows. Empty chains satisfy the bound since $N\ge d$.

Begin with $D=\varnothing$. The height of $U_0$ is at most $N$ by the $N$ diagonal packets. After processing level $j-1$, the current height of $U_j\setminus D$ is at most $N-j+1$ by nesting. If it exceeds $N-j$, deleting the remaining allowed owners in $Y$ lowers it. Apply the two-chain lemma to $U_j\setminus D$ and add at most two of those owners to $D$. All previous inequalities persist. This gives $D\subseteq Y$, $|D|\le 2d$, and $\operatorname{ht}(U_j\setminus D)\le N-j$ at every level. For $d=0$ this simply gives $D=\varnothing$.

**Height after the smaller deletion.** An off-chain point with a window is above every representative strictly before its window and below every representative strictly after it. These comparisons have the following consequences in the selected prefix.

- A terminal owner cannot precede a terminal representative. It also cannot precede an earlier owner or any extra demand: a representative in that point's window lies strictly below the terminal owner. For a terminal extra demand use a sufficiently deep representative of the terminal block. Thus the terminal owners form an upper set here.
- Above a terminal representative, a chain can continue only through terminal representatives or terminal owners, with strictly increasing labels. An earlier owner cannot be above the representative, since it is incomparable with its own earlier representative. Within the terminal block, an owner cannot precede a point of the same or a smaller label: use the diagonal antichain at equality and the earlier label's representative for a strict reversal.

If a chain meets a terminal representative, keep its prefix through the first such representative and replace the rest by all later selected terminal representatives. This does not shorten the chain, and the result avoids $Y$. Hence its original length was at most $L_0+N$. Otherwise the chain has an initial portion from the earlier selected blocks and the extra demands, followed by terminal owners. The initial portion has at most $L_0+d$ elements by the earlier diagonal rows and the singleton extra demands. A prefix of length at most $L_0$ leaves room for all $N$ owner labels. For a prefix of length $L_0+j$ with $j>0$, its suffix lies in $U_j\setminus D$ and has length at most $N-j$. This proves the same height bound in all cases.

Assign finite rank levels, with rank equal to longest chain length ending at a point minus one. The $L_0+N$ selected representatives themselves form a chain and therefore pin the ranks to their successive row indices. Every finite row is an antichain containing its representative.

**Restoration to full blocks.** Replace the partition of the whole prefix. Keep the new finite rows, and for each unselected label $s$ in the prefix install the diagonal row $\{c_s,a_s,b_s\}$. In particular, every previously discarded arrival from an unselected source goes back to that source, whether its former destination was selected, unselected, or in block $n+1$. Selected owners outside $D$ belong to finite rows. Exactly the owners in $D$ keep their old crossings or open-boundary deferrals. If block $n+1$ is already partitioned, remove from its rows every old arrival across cut $n$ that was pulled back; keep their representatives and the remaining occupants. No owner can skip block $n+1$. This accounts for every point and leaves all later outgoing states unchanged. On a finite horizon repair the cuts in descending order. This gives the bounds simultaneously on that horizon.

## Passing to infinitely many blocks

A boundary state is the actual set of crossing owners, identified by rail and source label. We give the local test because the dominance argument can change the arrival labels at a block.

For fixed finite incoming and outgoing states at block $n$, let $E$ consist of the incoming owners and $H_n$. For $M\ge1$, let $O_M$ be the ordinary owners at the top $M$ labels of the block, excluding the specified outgoing owners. States may send only owners whose windows enter the next block. The transition exists exactly when, for some $M$,
$$
\operatorname{ht}(E\cup O_M)\le M.
$$
Necessity follows by taking $M$ large enough to contain every landing in $E$. All retained owners from those $M$ labels must stay in those rows. For sufficiency, enlarging $M$ preserves the inequality since one new diagonal packet is an antichain. Take it large enough to include all outgoing source labels and make its deepest $|E|$ sites eligible for every member of $E$. For $x\in E$, let $p(x)$ be the largest size of a chain in $E$ ending at $x$. Place $x$ at depth $M-p(x)$. For $q\in O_M$, use the number of strict steps in a longest upward chain from $q$ in $O_M$. This depth meets its deadline since labels strictly increase upward. No $q$ can lie below any $x$: take a sufficiently deep representative below $q$ and incomparable with $x$. If $x<q$, concatenate the two chains just used; the height inequality puts $q$ strictly shallower than $x$. Comparable points within either group also have different depths. Restore the remaining owners diagonally. This checks the whole row and establishes the test, including $E=\varnothing$.

At cut $n$ retain the total budget $2d_n$. Classify the reachable states by their two counts and the strict order induced on their incoming labels, listed rail by rail in a fixed depth order. Within a class, prefer componentwise smaller depth vectors. A preferred vector matches each old arrival $x$ to a weakly greater owner $x'$ on the same rail. For a current extra demand or local owner $q$, the representative of the earlier source label of $x'$ is below $q$ and incomparable with $x'$. Thus $q<x'$ is impossible. If $x'<q$, then $x<q$ already held. The recorded internal order pattern preserves all arrival-to-arrival relations. Consequently, for **each fixed next outgoing state** and each $M$, the new test poset has no additional strict comparison under this identification and its height cannot increase. Exact landing depths may change: all the arriving windows include a common deep part of the block.

For each node of the bounded state tree separately, retain the minimal depth vectors among its attainable successors in each class. Dickson's lemma gives finitely many minima, and each vector lies above a minimum. There are finitely many classes at this cut. A discarded successor can be replaced by a retained one **attainable from that same parent**. If there was another state after it, the local test proves a transition to that very same next state. From that next state on, both the labels passed onward and the original suffix of transitions are unchanged. Starting at the root, repeat this replacement along any finite run. Lengths attainable before pruning are still attainable afterwards. The branching is finite at each node even when $d_n$ grows. König's lemma now gives an infinite run. Local partitions along it glue since each outgoing owner is exactly one incoming owner of the next block. This proves the simultaneous bound.

## Sharpness and nonvacillation

Fix an integer $d\ge1$. Use labels $s=(n,k)$, with $s<t=(r,\ell)$ iff $n<r$, or $n=r$ and $k>\ell$. Thus $m_n=(n,0)$. Put
$$
g(n,k)=\begin{cases}m_{n+1},&k<d,\\m_n,&k\ge d.\end{cases}
$$
The points are $c_s,a_s,b_s$ for every label, and $h_0,\ldots,h_{d-1}$. Write $x_s$ for either ordinary owner at $s$. The following list specifies the entire strict order.

- $c_s<c_t$ iff $s<t$. For ordinary owners $x_s,y_t$, $x_s<y_t$ iff $s<t$, so the two copies at the same label are incomparable.
- $c_t<x_s$ iff $t<s$; $x_s<c_t$ iff $g(s)<t$.
- $h_i<h_j$ iff $i<j$. Each $h_i$ is below every ordinary owner, is incomparable with every representative of block zero, and is below every representative of every positive block. There are no comparisons from ordinary owners or representatives into the $h$-chain.

**Transitivity.** We have $s\le g(s)$, and $g$ is nondecreasing both within blocks and across cuts. These facts check every mixed triple of representatives and owners. In particular $x_s<x_t<c_u$ gives $g(s)\le g(t)<u$, $c_r<x_s<c_u$ gives $r<s\le g(s)<u$, and $x_s<c_r<y_t$ gives $s\le g(s)<r<t$. The remaining mixed triples use transitivity of the label order or monotonicity of the representative inequalities. For a path starting at an $h_i$, the only potentially new type of endpoint is a representative above an owner. Such a representative has label strictly above $g(s)\ge m_0$ and hence lies in a positive block as required. These rules are irreflexive. They give precisely the windows specified by the theorem.

**Width and saturation.** The chains $C$, $\{h_0,\ldots,h_{d-1}\}+A$, and $B$ cover the poset. Each $\{c_s,a_s,b_s\}$ is an antichain of size three. Every off-chain point is incomparable with at least one member of $C$, so $C$ is inclusion-maximal. In Hollom's definition a chain is saturated if no outside point comparable with the whole chain can be inserted between two of its members. Maximality implies saturation here. Each $\omega^*$ block is infinite and co-well-founded. Thus $C$ itself is the forbidden saturated $\omega$-sum in the definition of vacillation. This distinguishes the example from the countable vacillating class in the known existence theorem. [Hollom, Definition 1.10 and Theorem 1.3](https://arxiv.org/html/2607.02500v2#S1)

**Partition and lower bound.** Place $h_k$ at $c_{(0,k)}$ for $k<d$. For every $n$ and $k<d$ place both owners of $(n,k)$ with $c_{(n+1,k)}$. For $k\ge d$ keep the diagonal triple. The rows exhaust all points and have the required incomparabilities. In any represented partition, each ordinary chain separately gives an injection $f$ from source labels to row labels with $f(s)\ge s$. All $d$ rows containing the comparable extra demands are distinct and outside the image of $f$. Iteration from each gives a strictly increasing sequence: a fixed point after the start violates injectivity, and two sequences cannot merge. A finite sum of $\omega^*$ blocks admits no infinite increasing sequence. Each sequence must cross every subsequent cut, and can cross only one cut in a step. This forces $d$ distinct crossings on each ordinary chain at every cut. Here $d_n=d$ everywhere, so equality is necessary.

## Verification scope

The companion file `SharpBoundedCrossings.lean` checks the induction giving $|D|\le 2d$ and all the intermediate height inequalities. Its abstract states represent subsets of the permitted deletion set. It assumes nesting, monotonicity under enlargement, the full-deletion height bounds, and the one-step two-owner height-reduction lemma. Use $U_0$ equal to the terminal owner set. The property $\mathrm{height}(U_j\setminus D)+j\le N$ avoids truncated subtraction. The finite graph lemma, the poset and rank arguments, countable assembly, and sharpness example above have mathematical proofs only.

Checked with Lean 4.3.0 (commit 8e5cf6466061) from this directory:

~~~sh
lean SharpBoundedCrossings.lean
~~~

The general finite-width existence question remains outside this result. [Hollom, Question 3.1](https://arxiv.org/html/2411.16844v5#S3)
