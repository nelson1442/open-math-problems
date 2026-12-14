# Maximum inversions in odd labelled chip-firing

**Result.** Start with (2m+1) distinctly labelled chips at the origin. A move chooses two chips at one site, sends the smaller label left and the larger right by one step. Among all reachable terminal configurations, the maximum inversion count is exactly (m).

An inversion is a pair whose larger label lies to the left of the smaller. The result is both a universal upper bound and a matching construction for every (m), including (m=0). It does not assert uniqueness of the terminal order or settle the separate random-sorting conjecture.

This is the inversion question in Hopkins, McConville, and Propp's *Sorting via chip-firing*: [Conjecture 26 in the original preprint](https://arxiv.org/pdf/1612.06816v1#page=15), [Conjecture 27 in the journal version](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p13/pdf/#page=17).

## Proof and verification

- [Lean theorem `PaidSharp.exact_maximum`](../problems/chip-firing/lean-v8/PaidSharp.lean#L76), with both the upper bound and attainment.
- [Proof-bundle notes](../problems/chip-firing/lean-v8/README.md) and [verification steps](../docs/verification.md#odd-labelled-chip-firing).
- [Earlier finite checks and obstructions](../problems/chip-firing/README.md). The finite enumerations are evidence about those sizes only.

The repository provides a Lean formalization, not a claim of peer-reviewed acceptance.
