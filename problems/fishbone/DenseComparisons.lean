import Lean

namespace Fishbone.Dense

universe u v w

variable {P : Type u} {I : Type v} {C : Type w}

/-- A candidate comparison, in distinct regions of an open interval,
    with specified colors at the two ends. -/
structure Test (lt : I → I → Prop) (region : P → I) (color : P → C)
    (lo hi : I) (colors : C × C) (x y : P) : Prop where
  left : lt lo (region x)
  forward : lt (region x) (region y)
  right : lt (region y) hi
  first : color x = colors.1
  second : color y = colors.2

def Uniform (le : P → P → Prop) (lt : I → I → Prop) (region : P → I)
    (color : P → C) (lo hi : I) (colors : C × C) : Prop :=
  (∀ x y, Test lt region color lo hi colors x y → le x y) ∨
  (∀ x y, Test lt region color lo hi colors x y → ¬ le x y)

private theorem restrictUniform {le : P → P → Prop} {lt : I → I → Prop}
    {region : P → I} {color : P → C} {lo hi a b : I} {colors : C × C}
    (trans : ∀ {i j k}, lt i j → lt j k → lt i k)
    (left : lt lo a) (right : lt b hi)
    (h : Uniform le lt region color lo hi colors) :
    Uniform le lt region color a b colors := by
  have lift : ∀ x y, Test lt region color a b colors x y →
      Test lt region color lo hi colors x y := by
    intro x y t
    exact ⟨trans left t.left, t.forward, trans t.right right, t.first, t.second⟩
  cases h with
  | inl yes => exact Or.inl (fun x y t => yes x y (lift x y t))
  | inr no => exact Or.inr (fun x y t => no x y (lift x y t))

/-- On a dense index, finitely many color pairs can simultaneously be made
    universal or empty on one open subinterval. The hypotheses on the
    point order only require transitivity and the forward color-chain law. -/
theorem uniformSubinterval (le : P → P → Prop) (lt : I → I → Prop)
    (region : P → I) (color : P → C)
    (pointTrans : ∀ {x y z}, le x y → le y z → le x z)
    (indexTrans : ∀ {i j k}, lt i j → lt j k → lt i k)
    (dense : ∀ i j, lt i j → ∃ k, lt i k ∧ lt k j)
    (onColor : ∀ x y, color x = color y → lt (region x) (region y) → le x y)
    (pairs : List (C × C)) (lo hi : I) (hlt : lt lo hi) :
    ∃ a b, lt lo a ∧ lt a b ∧ lt b hi ∧
      ∀ p, p ∈ pairs → Uniform le lt region color a b p := by
  induction pairs with
  | nil =>
    let ⟨a, ha, hahi⟩ := dense lo hi hlt
    let ⟨b, hab, hb⟩ := dense a hi hahi
    exact ⟨a, b, ha, hab, hb, fun _ h => by cases h⟩
  | cons p tail ih =>
    let ⟨a, b, ha, hab, hb, tailUniform⟩ := ih
    cases Classical.em (∃ x y, Test lt region color a b p x y ∧ ¬ le x y) with
    | inl bad =>
      let ⟨x, y, t, hxy⟩ := bad
      refine ⟨region x, region y, indexTrans ha t.left, t.forward,
        indexTrans t.right hb, ?_⟩
      intro q hq
      cases hq with
      | head =>
        apply Or.inr
        intro x' y' u comp
        have hleft := onColor x x' (t.first.trans u.first.symm) u.left
        have hright := onColor y' y (u.second.trans t.second.symm) u.right
        exact hxy (pointTrans hleft (pointTrans comp hright))
      | tail _ h =>
        exact restrictUniform indexTrans t.left t.right (tailUniform _ h)
    | inr noBad =>
      refine ⟨a, b, ha, hab, hb, ?_⟩
      intro q hq
      cases hq with
      | head =>
        exact Or.inl (fun x y t =>
          Classical.byContradiction (fun h => noBad ⟨x, y, t, h⟩))
      | tail _ h => exact tailUniform _ h

/-- A cofinal run of selected points below an omitted region supplies a
    fresh actual incomparable point for every finite list of exclusions. -/
theorem freshEarlierWitness (le : P → P → Prop) (lt : I → I → Prop)
    (region : P → I) (selected : P → Prop) (y : P)
    (indexTrans : ∀ {i j k}, lt i j → lt j k → lt i k)
    (irrefl : ∀ i, ¬ lt i i)
    (choose : ∀ i, lt i (region y) →
      ∃ x, selected x ∧ lt i (region x) ∧ lt (region x) (region y))
    (noForward : ∀ x, selected x → lt (region x) (region y) → ¬ le x y)
    (noBackward : ∀ x, lt (region x) (region y) → ¬ le y x)
    (excluded : List P) (i : I) (gap : lt i (region y)) :
    ∃ x, selected x ∧ lt i (region x) ∧ lt (region x) (region y) ∧
      (¬ le x y ∧ ¬ le y x) ∧ x ∉ excluded := by
  induction excluded generalizing i with
  | nil =>
    let ⟨x, sx, lx, xu⟩ := choose i gap
    exact ⟨x, sx, lx, xu, ⟨noForward x sx xu, noBackward x xu⟩,
      fun h => by cases h⟩
  | cons a tail ih =>
    have skip : ∀ {z : P}, z ≠ a → z ∉ tail → z ∉ a :: tail := by
      intro z hne htail hmem
      cases hmem with
      | head => exact hne rfl
      | tail _ h => exact htail h
    let ⟨x, sx, lx, xu, inc, fresh⟩ := ih i gap
    cases Classical.em (x = a) with
    | inr different => exact ⟨x, sx, lx, xu, inc, skip different fresh⟩
    | inl same =>
      let ⟨z, sz, xz, zu, zinc, zfresh⟩ := ih (region x) xu
      have different : z ≠ a := by
        intro za
        have zx : z = x := za.trans same.symm
        exact irrefl (region x) (zx ▸ xz)
      exact ⟨z, sz, indexTrans lx xz, zu, zinc, skip different zfresh⟩

end Fishbone.Dense
