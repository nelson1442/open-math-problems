# Fishbone for finite-width posets

**Result.** Every partially ordered set of finite width admits a partition into antichains and a single chain that meets every part. The chain meets each part exactly once. The theorem does not require the poset to be countable or nonempty.

This addresses [Hollom and Shaw, Conjecture 4.3](https://arxiv.org/pdf/2511.13709#page=11), numbered Conjecture 16 in the [journal version](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i2p11). Finite width means **one finite bound** on all antichain sizes; it does not suffice that every individual antichain is finite.

## Proof and verification

- [Lean theorem `finiteWidthFishbone`](../problems/fishbone/lean-r10/FiniteWidthFishbone.lean#L8597), written with the order and partition hypotheses explicit.
- [Proof-bundle notes](../problems/fishbone/lean-r10/README.md) and [verification steps](../docs/verification.md#fishbone).
- [Earlier partial arguments](../problems/fishbone/README.md). These include additional hypotheses and are not substitutes for the full Lean theorem.

The repository provides a Lean formalization, not a claim of peer-reviewed acceptance.
