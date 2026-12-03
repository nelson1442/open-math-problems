# The width-three fishbone conjecture

**Status: open at width three.** Can every width-three poset be partitioned into antichains with a single chain visiting every part? See [Hollom and Shaw, Conjecture 4.3](https://arxiv.org/pdf/2511.13709#page=11) and [Hollom's distinction from the disproved unrestricted conjecture](https://arxiv.org/pdf/2411.16844).

## Starting argument (known special case)

This locally finite incomparability case is [Zaguia’s Theorem 6](https://www.sciencedirect.com/science/article/abs/pii/S0012365X2400270X). Assume each element is incomparable to only finitely many others. Assign each element a representative, either itself or one of those incomparable neighbours. Require the representative to represent itself, the fibers to be antichains, and all representatives to form a chain. These are finite-domain constraints. For any finite set of constraints, take the finite induced poset on all variables and named candidate vertices. By Mirsky's theorem, a longest chain meets every member of a partition into the minimum number of antichains; assign the chain vertex in each part as its representative. Propositional compactness then gives a global assignment.

This proof does not extend directly to unrestricted incomparability neighborhoods: a sequence of representatives can escape every finite set. The next proof target is to prevent that escape in a width-three class with genuinely infinite neighborhoods.

## Checked Lean lemma

[`RepresentativeFibres.lean`](RepresentativeFibres.lean) proves that an idempotent representative assignment with comparable representatives and antichain fibres gives the required partition and chain. It does **not** construct an assignment for a width-three poset and is not a proof of the conjecture. Verified with Lean 4.3.0 (`8e5cf6466061`) using `lean problems/fishbone/RepresentativeFibres.lean`.
