# Odd labelled chip-firing: maximum inversions

**Status: open in the checked literature.** With 2m+1 distinct labels at zero, choose any two chips sharing a position. Move the smaller label left and the larger right. [Hopkins, McConville, and Propp, Conjecture 27](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p13/pdf/#page=17) asks whether the largest number of inversions among terminal permutations is m.

The lower bound is known: leave the smallest label at zero and stabilize the other 2m chips. The even sorting theorem puts those chips in order on both sides, leaving exactly m inversions involving the smallest chip. The open direction is the upper bound.

## Reproduced finite cases

Run `python3 problems/chip-firing/enumerate.py 3 5 7 9` from the repository root. It explores every legal transition from the origin and deduplicates exact states.

| Chips | Reachable states | Final permutations | Maximum inversions |
|---:|---:|---:|---:|
| 3 | 4 | 3 | 1 |
| 5 | 56 | 12 | 2 |
| 7 | 1,699 | 54 | 3 |
| 9 | 84,793 | 232 | 4 |

These reproduce published small cases, not the general conjecture. Next: test whether an inversion can be charged injectively to an occupied position on one side of zero.
