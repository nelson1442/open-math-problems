# Mandatory comparisons at the end of the good prefix

In the one-cancellation analysis, \(Q\) is the reduced state before the last two extremal moves. Up to \(Q\), all projected slides are the required net crossings. The two exterior blocks are the final occupied sites strictly outside the two holes \(p,q\) in the stabilized middle configuration. See [ExteriorRanks.md](ExteriorRanks.md) for their label order.

**At the first instant both exterior blocks are full, the middle chips have already reached \(Q\).** There is no subsequent phase of labelled sorting inside the confined interval. The rank information must therefore enter through the firings that finish the exterior blocks. I found a forced chain of comparisons among those firings and a seven-chip replay where an inner label is still two sites from its target with just one exterior site left to fill.

### The last extremal move forces a chain

Write \(x=-i,\ v=j,\ p=x-1,\ q=v+1\), with \(i+j=m-1\). For a middle configuration \(c\), let \(S(c)\) be its **ordinary unlabelled stabilization**, and let \(R_s(c)\) count the firings still required at site \(s\) in that stabilization. Then
\[
R_s(c)=W_s(S(c))-W_s(c),\qquad
W_s(c)=\sum_{r<s}(s-r)c(r).
\]
A firing at \(s\) increases \(W_s\) by one, and every other firing leaves it unchanged.

Suppose the last good extremal move is made by the largest label. It moves from \(v-1\) to \(v\), sending its middle partner from \(v-1\) to \(v-2\). The stabilized middle configuration changes by moving one chip from \(p\) to \(p-1\), since its left hole advances from \(p-1\) to \(p\). Subtracting the two moment changes gives the exact identity
\[
R_s(c_{\rm after})-R_s(c_{\rm before})
=\mathbf 1_{\{p\le s\le v-2\}}.
\]
Thus **every site from \(p\) through \(v-2\) must still fire**. If the smallest label makes the last good move, reflection gives the interval \([x+2,q]\). Both intervals contain \(m-1\) sites.

After this extremal move, all firings up to \(Q\) use middle labels. Since their final configuration is stable, a site can receive at most one chip after its last firing. Site \(p\) ends empty and can receive none. Consequently, the last firings on the mandatory interval occur in the order
\[
v-2,\ v-3,\ \ldots,\ p.
\]
Indeed, \(p+1\) must finish before \(p\). Once a site has one neighbor firing later, its other neighbor must finish earlier. Each comparison along the chain has exactly two chips. Its smaller output waits for the next comparison to the left. The reflected chain runs from \(x+2\) up to \(q\) and carries the larger output rightward. These comparisons occur in the original labelled history, even when other firings occur between them.

To deduce the timing result, suppose both exterior blocks are full. The left block alone forces all \(j\) good moves of the largest label to have occurred. Otherwise the current stabilized middle would still have a hole inside that filled block and would have smaller \(W_p\) than the raw configuration, which is impossible. The right block likewise forces all \(i\) moves of the smallest label. Equality in the two exterior moments then shows that neither \(p\) nor \(q\) can fire again.

In the largest-label-last case, the last firing at \(p\) has therefore occurred, so the whole mandatory chain has finished. If \(v-1\) fired at all after the extremal move, it adjoined that chain and also finished before \(p\). A further firing at \(v\) would send a chip into the final hole \(q\). This exhausts the possible remaining middle firings. Reflection proves the other case.

### A bound on the two endpoint labels

The last firing at \(p\) sends label \(j+1\) to \(p-1\), by the exterior-rank theorem. Its larger partner stays at \(x\), since any later firing at \(x\) would refill \(p\). If that partner is \(r\), the fact that it visited \(p=-m+j\) gives \(r\le 2j+2\) by the Hopkins–McConville–Propp position bound. Hence
\[
j+2\le \operatorname{label}_Q(x)\le 2j+2,\qquad
2m-2i\le \operatorname{label}_Q(v)\le 2m-i.
\]
In particular, the left endpoint occupant is within one rank of its target when \(j=1\), and the right endpoint occupant is within one when \(i=1\). [Hopkins–McConville–Propp, Lemma 12](https://arxiv.org/pdf/1612.06816#page=9)

### A two-site displacement one exterior vacancy before \(Q\)

Start seven chips at zero and fire the following pairs. Each token gives the smaller and larger label.

```text
23 45 24 46 56 57 45 15 24 | 35 56 | 14 57 35
```

At the first bar the positions, in label order, are
\[
(-1,-3,1,-1,1,2,1).
\]
Both extremes have completed their good moves. The left exterior site \(-3\) is full, and the right exterior site \(3\) is still empty. Label \(3\) is at \(1\), **two sites right** of its target \(3-m-1=-1\).

The only available middle firing is `35` at site \(1\), followed by `56` at site \(2\). These are precisely the reflected mandatory chain \([x+2,q]=[1,2]\). At the second bar, label \(3\) is at zero and the middle word is \(2,4,3,5,6\). The final three firings use the sorted last-triple choice and give \(2134576\).

The remaining proof target is to control **which labels enter the forced chain**. The moment identity determines its sites and direction. It does not yet exclude, for example, label \(6\) as the partner sent to \(x\) when \(j=2\), where the desired endpoint bound is \(5\). The all-size one-sided result remains separate. The inner-rank inequality and the general inversion conjecture remain open.

The seven-chip trajectory, mandatory middle firing sites, and final word were independently replayed. This is a paper reduction, not a full proof or a Lean formalization.
