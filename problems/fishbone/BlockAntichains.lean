import Lean

namespace Fishbone.Blocks

/-- The relation holds between each list entry and every later entry. -/
def OrderedPairs {A : Type u} (r : A → A → Prop) : List A → Prop
  | [] => True
  | a :: tail => (∀ b, b ∈ tail → r a b) ∧ OrderedPairs r tail

/-- Some point in the target block bounds the entire source block. -/
def BlockBound {P : Type u} {I : Type v} (le : P → P → Prop) (block : P → I)
    (i j : I) : Prop :=
  ∃ y, block y = j ∧ ∀ x, block x = i → le x y

theorem blockBoundTrans {P : Type u} {I : Type v} {le : P → P → Prop}
    {block : P → I} (trans : ∀ {x y z}, le x y → le y z → le x z)
    {i j k : I} (hij : BlockBound le block i j)
    (hjk : BlockBound le block j k) : BlockBound le block i k := by
  let ⟨y, hy, hi⟩ := hij
  let ⟨z, hz, hj⟩ := hjk
  exact ⟨z, hz, fun x hx => trans (hi x hx) (hj y hy)⟩

/-- Between two blocks in forward index order, no comparison goes backward,
    and no member of the later block bounds the entire earlier block. -/
def Hard {P : Type u} {I : Type v} (le : P → P → Prop) (block : P → I)
    (i j : I) : Prop :=
  (∀ x y, block x = i → block y = j → ¬ le y x) ∧
  (∀ y, block y = j → ∃ x, block x = i ∧ ¬ le x y)

theorem hardOfNoBound {P : Type u} {I : Type v} {le : P → P → Prop}
    {block : P → I} {i j : I}
    (forward : ∀ x y, block x = i → block y = j → ¬ le y x)
    (noBound : ¬ BlockBound le block i j) : Hard le block i j := by
  refine ⟨forward, ?_⟩
  intro y hy
  apply Classical.byContradiction
  intro hn
  apply noBound
  refine ⟨y, hy, ?_⟩
  intro x hx
  exact Classical.byContradiction (fun hxy => hn ⟨x, hx, hxy⟩)

private theorem mapMember {A : Type u} {B : Type v} (f : A → B)
    {a : A} {as : List A} (h : a ∈ as) : f a ∈ as.map f := by
  induction h with
  | head xs => exact List.Mem.head _
  | tail x _ ih => exact List.Mem.tail _ ih

/-- In a chain, the larger of finitely many individual witnesses works
    simultaneously against the entire finite list. -/
private theorem simultaneousWitness {P : Type u} {I : Type v}
    (le : P → P → Prop) (block : P → I)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (total : ∀ x y, block x = block y → le x y ∨ le y x)
    (i : I) (inhabited : ∃ x, block x = i) (ys : List P)
    (individual : ∀ y, y ∈ ys → ∃ x, block x = i ∧ ¬ le x y) :
    ∃ x, block x = i ∧ ∀ y, y ∈ ys → ¬ le x y := by
  induction ys with
  | nil =>
    let ⟨x, hx⟩ := inhabited
    exact ⟨x, hx, fun _ h => by cases h⟩
  | cons a tail ih =>
    let ⟨u, hu, hua⟩ := individual a (List.Mem.head _)
    let ⟨v, hv, hvt⟩ := ih (fun y h => individual y (List.Mem.tail _ h))
    cases total u v (hu.trans hv.symm) with
    | inl huv =>
      refine ⟨v, hv, ?_⟩
      intro y hy
      cases hy with
      | head => exact fun h => hua (trans huv h)
      | tail _ h => exact hvt _ h
    | inr hvu =>
      refine ⟨u, hu, ?_⟩
      intro y hy
      cases hy with
      | head => exact hua
      | tail _ h => exact fun hxy => hvt _ h (trans hvu hxy)

/-- Every finite ordered list of pairwise hard blocks lifts, in the same
    order and with the same length, to an antichain of actual points. -/
theorem liftAntichain {P : Type u} {I : Type v}
    (le : P → P → Prop) (block : P → I)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (total : ∀ x y, block x = block y → le x y ∨ le y x)
    (inhabited : ∀ i, ∃ x, block x = i) (indices : List I)
    (hardPairs : OrderedPairs (Hard le block) indices) :
    ∃ xs : List P, xs.map block = indices ∧
      OrderedPairs (fun x y => ¬ le x y ∧ ¬ le y x) xs := by
  induction indices with
  | nil => exact ⟨[], rfl, True.intro⟩
  | cons i tail ih =>
    let ⟨xs, hmap, hanti⟩ := ih hardPairs.2
    have between : ∀ y, y ∈ xs → Hard le block i (block y) := by
      intro y hy
      exact hardPairs.1 _ (hmap ▸ mapMember block hy)
    let ⟨x, hx, hxy⟩ := simultaneousWitness le block trans total i
      (inhabited i) xs (fun y hy => (between y hy).2 y rfl)
    refine ⟨x :: xs, ?_, ?_, hanti⟩
    · exact (congrArg (fun a => a :: xs.map block) hx).trans
        (congrArg (List.cons i) hmap)
    · intro y hy
      exact ⟨hxy y hy, (between y hy).1 x y hx rfl⟩

end Fishbone.Blocks
