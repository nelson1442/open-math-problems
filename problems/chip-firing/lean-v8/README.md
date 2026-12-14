# Odd labelled chip-firing: the exact maximum number of inversions

For every natural number **m**, start **2m + 1** labelled chips at the origin.
Choose any two chips at the same integer site. Move the smaller label one
step left and the larger one step right. Stop when all sites hold at most
one chip.

An inversion is a pair of labels with the larger one strictly to the left.
The statement in [PaidSharp.exact_maximum](PaidSharp.lean#L76) has two parts:
every terminal position has at most **m** inversions, and some legal play
ends with exactly **m**. It does not assume a firing order or a sorted
endpoint.

The target is the inversion conjecture in Hopkins, McConville and Propp,
[Sorting via chip-firing, preprint p. 15, Conjecture 26](https://arxiv.org/pdf/1612.06816v1#page=15).
The numbering here refers to that preprint. The random-sorting conjecture
on the next page is a different question.

## Verify from source

Use a fresh checkout, Lean 4.19.0, a POSIX shell and `shasum`. No Mathlib
or Lake project is needed. From this directory:

```sh
lean --version
sh REBUILD.sh
```

The script checks the source hashes, sets the import path to this folder
and compiles all 89 modules in order with warnings treated as errors.
It creates local `.olean` files. The final axiom report for
`PaidSharp.exact_maximum` should list only `propext`, `Classical.choice`
and `Quot.sound`.

## Where to start the review

- [PaidStack.lean](PaidStack.lean#L8) defines the legal histories and terminal
  condition. Labels are 0 through 2m. Translating the sites by m does not
  change any comparison.
- [PaidHalt.lean](PaidHalt.lean#L56) counts inverted pairs directly. Its
  endpoint and identification lemmas connect that count to the terminal
  permutation used in [PaidTheorem.lean](PaidTheorem.lean).
- [PaidPeak.lean](PaidPeak.lean) and [PaidSharp.lean](PaidSharp.lean)
  give the matching construction. Hold the largest label at the origin
  and keep firing other pairs. The residual firing count proves this
  can reach a terminal position. Exactly m smaller labels then lie to its
  right.

Checking the formal statement against the paper is a separate step from
running Lean. Corrections to that correspondence are welcome.
