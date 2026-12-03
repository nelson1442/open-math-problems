# Inversions involving the extreme labels

**Partial result.** In an odd pile of \(2m+1\) chips, at most \(m\) terminal inversions involve the smallest or largest label. If the two outer labels of the last three-chip pile are fired, at most \(m-1\) inversions involve the extremes. Both bounds are sharp for \(m\ge1\). This does not bound inversions entirely among the other labels.

## Counting slides

The final unlabelled support is \([-m,m]\). Write \(-a,b\) for the final positions of the smallest and largest label, respectively. The extremes move only outward, so the number of inversions involving them is \(2m-a-b\). They cannot form an inversion with each other.

Remove the extremes and stabilize the unlabelled middle chips after each move for purposes of measurement only. A middle-middle firing leaves the measured state unchanged. A firing with exactly one extreme moves a middle chip by one step, so the measured state likewise makes a single slide, in the same direction, by [Hopkins, McConville and Propp, Lemma 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p13/pdf/#page=9). Let \(d\) be the number of firings between the extremes. They can meet only at the origin and separate forever as soon as either moves, so \(d\) is zero or one. There are \(a+b-2d\) measured slides.

The measured state starts at \([-m+1,m-1]\) and ends at \([-m,m]\setminus\{-a,b\}\). Its two tails each need one outward crossing per edge between their hole and their new endpoint. Thus at least \(m-a\) leftward and \(m-b\) rightward slides are required. Hence \(a+b\ge m+d\), proving the first bound. The number of cancelling pairs of edge crossings is precisely \(a+b-m-d\).

## Why the sorted final triple saves one

For \(m\ge2\), suppose \(a+b=m\). Then \(d=0\) and there are no cancelling crossings. Reflect if necessary so the last move involving an extreme is made by the minimum, from \(x=1-a\) to \(-a\). Its partner moves right from \(x\). The measured slide must be \(b\to b+1\): the only required rightward edges are in the right tail, and the final configuration has no vacant departure site in that tail except \(b\).

Let \(u,u'\) count subsequent unlabelled stabilization firings for the raw middle subsystem before and after that rightward push. Here \(x<b\). By subtracting the two stabilization equations, one obtains \(u'-u=\mathbf{1}_{[x+1,b]}\). Indeed, the discrete Laplacian of this finite interval indicator equals the measured slide minus the raw slide, and a finitely supported function with zero discrete Laplacian is zero. In particular \(u'(b)\ge1\). After the last extreme move all actual subsequent firings are middle-middle, ending stable, so there is a subsequent firing at \(b\). The maximum chip is already at \(b\), and that site's last firing leaves it behind.

To see why this forces the global last move, mark the last firing at each active site. After a site's marked firing, at most one chip may be received there, since the final support has one chip per site. Thus at most one neighboring site fires later. The times of marked firings increase along the active interval toward one peak, then decrease. A chip sent by a marked firing can only participate in another marked firing later: any destination firing returns one chip, and there can be at most one. It follows that all marked firings can be put after the unmarked ones without changing the pairs or their relative order among marked firings. Just before this final layer, the consecutive active interval \([-m+1,m-1]\) has two chips at each end and one per interior site, obtained by reversing one unlabelled firing per active site from the terminal occupancy. The two ends fire inward. Each marked firing uses its site's only pair, until three chips meet at the peak. Only this globally last firing can leave an occupied active site while firing. Thus it leaves the maximum behind, which firing the outer two labels of the triple would not do.

The \(m=1\) case follows directly from the three possible first pairs. For sharpness, hold the smallest chip at zero while the \(2m\) others undergo an even stabilization. Leaving the smallest out of the last firing gives \(m\) inversions involving it; firing the outer two of the final triple instead gives extreme positions \(-1,m\) and \(m-1\) inversions.

## Remaining question

For a sorted-triple ending, the general upper bound would follow from bounding inversions among the middle labels by \(a+b-m-1\). The first unresolved case here is \(a+b=m+1\), which would force the middle labels to be sorted. Exhaustive enumeration for 3, 5, 7, 9 and 11 chips confirmed the extreme bounds and found no exception to that first case. This is a paper argument with finite computational checks; it is not a Lean formalization of the bound or a proof of the general conjecture. No novelty claim is made.
