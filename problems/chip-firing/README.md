# Odd labelled chip-firing: maximum inversions

> **Historical notes.** The status statements below predate the full [odd inversion Lean result](../../results/odd-chip-firing.md).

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

These reproduce published small cases, not the general conjecture.

## A checked obstruction to deleting two labels

[DeletionWitness.lean](DeletionWitness.lean) checks that seven chips can end in the order `1236547`. The labels 4, 5 and 6 make a decreasing triple and account for all three inversions. Removing any of them loses at least two inversions. Removing two labels outside the triple leaves three, which no legal five-chip ending attains. The file also checks the exhaustive finite five-chip calculation: no legal run takes a sixth step, and no terminal state has more than two inversions.

Run `lean problems/chip-firing/DeletionWitness.lean` with Lean 4.3.0. This disproves a proposed induction for arbitrary terminal words, **not** the inversion conjecture. The final firing in this witness uses labels 3 and 5 from the pile (3, 5, 6). It does not rule out trying deletion only after firing the outer pair of the final pile, which leaves those three labels in order.

## The narrower deletion question

In a run’s last triple, fire its smallest and largest labels to leave those three labels in sorted order. Can we always delete two labels involved in no inversion and realize the resulting relative order with two fewer chips? The generic counterexample above does not answer this question.

Run `node problems/chip-firing/check-sorted-deletion.cjs` for the exhaustive nine- and eleven-chip check. At eleven chips it finds 819 terminal words and a maximum of five inversions. Across 1,097 penultimate states, the sorted final choice yields 260 distinct words, all of which admit the narrower deletion to a reachable nine-chip ending. These are finite computational checks, not a Lean proof of the general deletion claim.

The same Lean file now checks the sorted variant: change just the last pair from `(3,5)` to `(3,6)`. The ending is `1235647`. Of its inversion-free labels, 1, 2 and 3 lie left of zero and 7 lies right. Choosing one from each side yields `12453`, which the five-chip enumeration rules out; choosing two from the left yields the replayable `13425`. The narrower conjecture therefore cannot require symmetric deletion or deletion of both extreme labels.
