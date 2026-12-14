# A chain meeting an antichain partition

The theorem [finiteWidthFishbone](FiniteWidthFishbone.lean#L8597) addresses
Hollom and Shaw, [Counterexamples to conjectures on strong maximality and
minimality, p. 11, Conjecture 4.3](https://arxiv.org/pdf/2511.13709#page=11).

For a partially ordered set with **one finite upper bound** on all antichain
sizes, it gives a chain and a partition into antichains such that the chain
meets every part. No countability or nonemptiness assumption is made. This is
not a claim about orders whose antichains are each finite but have unbounded
sizes.

## Verify from source

The single file imports only Lean. From this directory, using the pinned
Lean 4.3.0 or Lean 4.19.0:

```sh
shasum -a 256 -c SOURCES.sha256
lean --version
lean -j2 -DwarningAsError=true FiniteWidthFishbone.lean
```

No Lake or Mathlib is needed. The final three axiom reports should list
only `Classical.choice`, `Quot.sound` and `propext`, in any order.

## Where to start the review

The final statement is written without project-specific predicates.
The input says any list of w + 1 points from a single antichain repeats a
point. The output says C is a chain; each point lies in exactly one row;
every row is an antichain; and each row meets C. Hence each intersection
contains exactly one point.

The [equivalence near the start](FiniteWidthFishbone.lean#L238) connects
row partitions to representatives. At the end,
[finiteWidthSpine](FiniteWidthFishbone.lean#L8580) joins the cardinal
reduction to the singular case, before the proof returns to the expanded
statement. Earlier module names in comments are section markers, not
files the checker needs.

Checking the formal statement against the paper is a separate step from
running Lean. Corrections to that correspondence are welcome.
