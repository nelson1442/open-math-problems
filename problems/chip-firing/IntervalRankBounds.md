# Rank constraints before the final interval sweep

This note concerns a reachable seven-or-more-chip configuration \(Q\) just before a restricted sweep, not all stable odd configurations. Write \(n=2m+1\) and suppose the extreme labels are at \(x=-i\), \(v=j\), where \(i+j=m-1\) and \(i,j\ge0\). The middle labels occupy \([-m,m]\) except \(x-1\) and \(v+1\). Some interior sites consequently hold both an extreme and a middle chip. This configuration is targeted in the one-cancellation approach following the [extreme-label bound](ExtremeInversions.md).

## Temporary inversions involving the smallest middle label

If \(j>0\), the left endpoint \(-m\) is occupied by a middle chip. [Hopkins, McConville and Propp's position bound, Lemma 12](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p13/pdf/#page=10), permits only labels 1 and 2 there. Because label 1 is at \(x>-m\), label 2 is the leftmost middle chip and makes no inversion.

If \(j=0\), the largest chip has never moved and can be removed from the entire history. This gives a legal even history reaching \(Q\) minus that chip. The remaining even moves at \(x,x+1,\dots,0\) are forced: the first site has a pair and sends a chip into its right neighbor, while the left outer hole is filled; this repeats until the right hole is filled. The sorting on the middle chips inside \([x,0]\) is one left-to-right bubble pass. By [the even sorting theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p13/pdf/#page=10), label 2 ends at \(x\); it must have started first or second within that interval, since the pass moves any element left by at most one position. No exterior middle chip lies to its left. If it starts second, the first middle chip is label 3: the even position bound allows only ranks 1, 2 and 3 at \(x=1-m\), and label 1 is the other chip at \(x\). Thus the only possible inversion involving label 2 is a \(3,2\) at \(x,x+1\), with \(x=x+v\). Reflection handles the largest middle label.

In the one-sided case the interval word is a concatenation, in rank order, of blocks of the form \(k,1,2,\ldots,k-1\) after standardizing each block. One bubble pass sorts the word, so no element has two larger predecessors. In particular the elements smaller than the first element must come consecutively and in their own increasing order; otherwise a later smaller element would have two larger predecessors. Remove that initial block and repeat. The first block has length at most two by the label-2 argument. A corresponding restriction on every later block is not established.

## A small obstruction to reading the inversion off the projected move

On seven chips, take these 14 legal pairs, in order:

    (1,2) (3,4) (2,4) (2,5) (2,3) (3,6) (5,6) (4,6)
    (5,7) (3,5) (2,3)
    (4,7) (1,3)
    (3,5)

After pair 11 the label positions are \((-1,-3,-1,1,0,3,1)\), so \(x=-1,v=1\) and the middle word is \(23546\). After pair 14 the stable word is \(2134576\). The cancelling extreme move \((1,3)\) does not contain either member of the temporary inversion \((5,4)\), which the sweep repairs. This paper note and finite replay do not establish a bound for inversions entirely among the interior ranks.
