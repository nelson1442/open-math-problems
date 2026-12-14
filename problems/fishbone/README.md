# The width-three fishbone conjecture

> **Historical notes.** The status statements below predate the full [finite-width Lean result](../../results/fishbone.md).

**Status: open at width three.** Can every width-three poset be partitioned into antichains with a single chain visiting every part? See [Hollom and Shaw, Conjecture 4.3](https://arxiv.org/pdf/2511.13709#page=11) and [Hollom's distinction from the disproved unrestricted conjecture](https://arxiv.org/pdf/2411.16844).

## Starting argument (known special case)

This locally finite incomparability case is [Zaguia’s Theorem 6](https://www.sciencedirect.com/science/article/abs/pii/S0012365X2400270X). Assume each element is incomparable to only finitely many others. Assign each element a representative, either itself or one of those incomparable neighbours. Require the representative to represent itself, the fibers to be antichains, and all representatives to form a chain. These are finite-domain constraints. For any finite set of constraints, take the finite induced poset on all variables and named candidate vertices. By Mirsky's theorem, a longest chain meets every member of a partition into the minimum number of antichains; assign the chain vertex in each part as its representative. Propositional compactness then gives a global assignment.

This proof does not extend directly to unrestricted incomparability neighborhoods: a sequence of representatives can escape every finite set. The next proof target is to prevent that escape in a width-three class with genuinely infinite neighborhoods.

## Checked Lean lemma

[`RepresentativeFibres.lean`](RepresentativeFibres.lean) proves that an idempotent representative assignment with comparable representatives and antichain fibres gives the required partition and chain. It does **not** construct an assignment for a width-three poset and is not a proof of the conjecture. Verified with Lean 4.3.0 (`8e5cf6466061`) using `lean problems/fishbone/RepresentativeFibres.lean`.

## Scattered-index block special case

[Paper proof](ScatteredBlockIndices.md): a countable finite-width poset has a spine if it is partitioned into chain blocks with no greatest elements, indexed by a scattered order, and every comparison between blocks points forward. The proof uses a finite set of states at each stage of Hausdorff induction. [BlockAntichains.lean](BlockAntichains.lean) checks the finite antichain lifting step, not the entire theorem. The required block decomposition is an extra hypothesis; the general width-three question remains open.

## Arbitrary countable block indices

[Paper proof](DenseBlockIndices.md): the same theorem holds for **any** countable linear order of blocks, including the rationals. [DenseComparisons.lean](DenseComparisons.lean) formally checks two ingredients. The hypothesis of a forward decomposition into chains without greatest elements remains; the unrestricted width-three conjecture is still open.

## Finite caps on the blocks

[Paper proof and obstruction](FiniteCaps.md): finitely many exceptional top points can be absorbed without a condition on the cap, and infinitely many finite caps are allowed when each cap is bounded by a point of every later core. The proof also explains why one cannot always keep the original spine.

## One infinite cap group

[Paper proof](InfiniteCapCut.md): under the terminal-cut hypotheses, a width-two cap group with finite deadline sublevels can be handled by switching the spine. The note also characterizes when the original spine can reserve infinitely many slots. [CapRanks.lean](CapRanks.lean) checks the slot-rank lemma, not the complete switch theorem.

## Mixed bounded and unbounded deadlines

[One later chain](BoundedCapBlock.md) develops the switching argument for an arbitrary-order-type bounded cap chain. [The stronger terminal theorem](TwoLaterChains.md) removes the prescribed later-chain restriction when the bounded ideal is one chain or two mutually incomparable chains and the other deadline sublevels are finite. [TwoLaterChains.lean](TwoLaterChains.lean) checks the key comparability and tail lemmas. A general bounded cap ideal with cross-comparisons is not covered.

## Single terminal cut with unbounded deadlines

[Paper proof](AlternatingPivots.md): a countable width-three poset satisfying the single terminal cut hypotheses has a spine, without a finite-sublevel or cross-comparison restriction. [AlternatingPivots.lean](AlternatingPivots.lean) checks key strip and assembly lemmas. Multiple cuts, a nonterminal block, and the unrestricted conjecture are not settled by this theorem.

## Nonterminal cut with one cap group

[Paper proof](NonterminalCut.md): one width-two cap group can be absorbed before an arbitrary remaining chain, under the stated deadline and incomparability hypotheses.

## Sharp crossing bound for a prescribed chain

[Paper proof and sharp example](SharpBoundedCrossings.md): for a prescribed chain made of reversed blocks and two ordered chains of off-spine points, bounded by the stated one-block window hypothesis, feasible finite prefixes with an open last cut give a global partition. At most twice the accumulated extra demands need to cross any cut, and that coefficient is sharp. [SharpBoundedCrossings.lean](SharpBoundedCrossings.lean) checks the nested deletion induction, not the countable theorem or the full conjecture.

## Prescribed-spine compactness with moving demands

[Consolidated paper proof](PrescribedSpineCompactness.md): the sharp crossing theorem extends to arbitrary ordinary-window reach and extra points with finite moving windows. Open finite horizons characterize feasibility under the stated decomposition. An exact-width-three example shows why not every spine admits that decomposition. [PrescribedSpineCompactness.lean](PrescribedSpineCompactness.lean) checks the abstract budget and invariant steps, not the full theorem.

## Coinitial vacancies on a prescribed chain

[Paper proof and obstruction](CoinitialVacancyManuscript.md): complete finite horizons characterize simultaneous coinitial vacancies on reversed blocks when exceptions have monotone interval windows and use distinct sites. The note also gives a local height test for shared rows and shows why separate per-chain tests fail. The global shared-row case and unrestricted spine selection remain open. This manuscript is not a Lean formalization.
