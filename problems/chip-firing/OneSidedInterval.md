# The one-sided case and a six-hole obstruction

For an odd pile of \(2m+1\) chips, choose the outer pair in the final triple. If the smallest and largest labels finish at \((-m,1)\) or \((-1,m)\), then all middle labels finish in increasing order. The corresponding interior case remains open.

### Proof of the one-sided case

By reflection, take the final extreme positions to be \((-m,1)\), with \(m\ge2\), and put \(x=1-m\). The case \(m=1\) has only one middle label.

First, the last firings on \(I=[x,0]\) can be deferred together **while preserving their labelled pairs**. After a site's last firing, it can receive at most one more chip, since it ends with one. Consequently, if a neighboring site fires later, its sole later firing is its last. The times of the last firings therefore increase toward a single peak. The final move of the largest label, from \(0\) to \(1\), occurs after every firing at \(1\). Otherwise that label would participate in the last firing there, which has either two chips or the sorted final triple. A later firing at \(0\) would then put a second chip at \(1\). Thus this extremal move is the last at \(0\). The smallest label's arrival at \(-m\) is likewise the last firing at \(x\). The peak lies in \(I\), and any later firing that uses an output from a last firing in \(I\) is itself a last firing in \(I\). Moving these events to the end in their original relative order preserves legality.

Immediately before this suffix, label \(2m+1\) is still at zero and has never fired. Delete it. The prefix is now a legal history on \(2m\) chips, and its remaining even firings are exactly
\[
x,\ x+1,\ \ldots,\ 0
\]
in that order. This follows by undoing the suffix in the unlabelled final configuration. After the deletion, \(x\) is the sole site that can fire, and the extra chip travels right one site per firing.

In the even Klivans–Liscio grid, use coordinates \((X,Y)\) with firing site \(X-Y\). The remaining firings form the column \(X=0\). In the completed rectangle \(1\le X\le m-1\), each comparator sends its smaller input toward decreasing \(X\) and its larger input into the next row. These are actual chip paths. The grid lemma gives exactly two chips at each comparator, and the neighboring-site ordering prevents an intervening firing from consuming an output before its successor. [Klivans–Liscio, Lemma 2.6 and the proof of Lemma 2.9](https://arxiv.org/pdf/2006.12324#page=6)

Index the rows by \(t=m-1-Y\). Let \(o_t\) be the chip row \(t\) sends into the unfinished column. The row compares its east input successively with every chip retained from the preceding row, so \(o_t\) is the minimum of that entire pool. The other chips remain available in the next row. Let \(L\) be the other input to the first unfinished comparator. At \(Q\), \(L,o_0\) are together at \(x\), and \(o_t\) is at \(x+t\) for \(1\le t\le m-1\).

Two trajectory bounds determine these outputs. Since \(L\) reaches \(1-m\), its rank is at most \(3\). A rank \(k\) entering from the east in row \(t\) visits site \(t\), so \(t\le\lfloor k/2\rfloor\). All north inputs are available in row zero. Thus every rank other than \(L\) is available by row \(\lfloor k/2\rfloor\), unless already emitted. [Hopkins–McConville–Propp, Lemma 12](https://arxiv.org/pdf/1612.06816#page=9)

Of \(1,2,3\), one is \(L\), and at most one can arrive after row zero since the only possible later inlet is the single east inlet of row one. Rank \(1\) cannot arrive late. It follows that
\[
\{L,o_0,o_1\}=\{1,2,3\},\qquad 1\in\{L,o_0\}.
\]
For \(t\ge2\), suppose \(L\) and the earlier outputs account for ranks \(1,\ldots,t+1\). Rank \(t+2\) is available because \(\lfloor(t+2)/2\rfloor\le t\). It is the smallest remaining rank, so \(o_t=t+2\). This proves the induction.

After removing label \(1\), the middle word on \(I\) therefore starts with \(2,3\) or \(3,2\), followed by \(4,5,\ldots,m+1\). The chips farther right are already at their even sorted positions. In the original odd suffix, if the first two middle labels are inverted, they meet either in the inward sweep or at the sorted peak. They leave in order. Reflection gives the other one-sided case.

### Why the four-hole argument does not iterate

Here is a replay at \(n=9\). Each two-digit token is a firing pair, with the smaller label first. Both histories start at zero.

```text
A   23 45 24 35 34 67 36 23 47 46 34 48 68 69 46 16 34 14
B   12 34 24 25 23 36 56 46 57 35 23 47 45 34 48 58 59 45 34 14
```

The entries below give the positions in label order and the vacant sites after ordinary stabilization of the surviving chips.

| History | Positions of labels \(1,\ldots,9\) | Holes after deleting \(1,2,8,9\) | Holes after deleting \(1,2,3,7,8,9\) |
|---|---|---|---|
| A | \((-2,-3,-3,0,2,1,2,2,1)\) | \(\{-4,-2,0,4\}\) | \(\{-4,-3,-2,-1,3,4\}\) |
| B | \((-2,-3,-3,0,0,3,2,2,1)\) | \(\{-4,-2,0,4\}\) | \(\{-4,-3,-2,0,2,4\}\) |

The six tagged positions agree coordinate by coordinate. Adding back label \(3\) fills the hole at \(-3\) in both histories. Adding back label \(7\) at \(2\) **merges the holes \(-1,3\) into \(0\)** in A, and **fills the hole at \(2\)** in B. This gives exactly the same four-hole set by two different mechanisms. In particular, the six-hole set cannot be recovered from the six tagged positions and the four-hole set, even at \(i+j=m-1\).

These prefixes also satisfy the continuation requirement. Append `23 57 56 45 68 56 78 67` to A, or `23 45 78 57 68 67` to B. Both reach the identical reduced state
\[
Q=(-2,-4,-2,-1,0,1,3,4,1).
\]

The seven-chip hidden-swap control still behaves differently. In the following replay, the first bar marks \(Q\) and the second marks the final triple.

```text
12 34 24 25 23 36 56 46 57 35 23 | 47 13 | 35
```

At \(Q\) the middle word is \(2,3,5,4,6\). The last triple is \(3,4,5\), its sorted choice is \(35\), and the terminal word is \(2134576\). Thus a temporary interior inversion genuinely can survive to the common interval layer.

The next interior target is narrower than reconstructing six holes throughout the history. When \(j\ge2\) and both extremes have moved, site \(-m+1\) is occupied at \(Q\), label \(2\) is already at \(-m\), and the position bound leaves only labels \(3\) and \(4\) as candidates at \(-m+1\). Proving that **label \(3\) occupies that site at \(Q\)** would settle the next endpoint rank. The nine-chip collision shows why such a proof can allow different earlier hole trajectories to merge during middle stabilization.

The one-sided argument is a paper proof, not a Lean formalization. Both nine-chip histories, all four stabilized hole sets, and the common continuation were independently replayed. No general inversion bound or novelty claim is made.
