import Lean

namespace Fishbone.CrossedIdeal

def Inc {P : Type u} (le : P → P → Prop) (x y : P) : Prop :=
  ¬ le x y ∧ ¬ le y x

def WidthTwo {P : Type u} (le : P → P → Prop) : Prop :=
  ∀ x y z, Inc le x y → Inc le x z → Inc le y z → False

def BoundsComplement {P : Type u} (le : P → P → Prop) (x : P) : Prop :=
  ∃ t, le x t ∧ ∀ z, ¬ le x z → le z t

/-- An incomparable pair inside an upper cone bounds its complement
    from above as soon as the pair has a common upper bound. -/
theorem boundFromPair {P : Type u} (le : P → P → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (width : WidthTwo le) {x u v t : P} (xu : le x u) (xv : le x v)
    (uv : Inc le u v) (ut : le u t) (vt : le v t) :
    ∀ z, ¬ le x z → le z t := by
  intro z xz
  apply Classical.byContradiction
  intro zt
  exact width u v z uv
    ⟨fun uz => xz (trans xu uz), fun zu => zt (trans zu ut)⟩
    ⟨fun vz => xz (trans xv vz), fun zv => zt (trans zv vt)⟩

/-- A failure to bound the complement of a cone in a directed
    width-two poset makes that cone a chain. -/
theorem coneTotalOfFailure {P : Type u} (le : P → P → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (width : WidthTwo le) (directed : ∀ u v, ∃ t, le u t ∧ le v t)
    {x : P} (fails : ¬ BoundsComplement le x) :
    ∀ u v, le x u → le x v → le u v ∨ le v u := by
  intro u v xu xv
  by_cases huv : le u v
  · exact Or.inl huv
  · apply Or.inr
    apply Classical.byContradiction
    intro hvu
    let ⟨t, ut, vt⟩ := directed u v
    exact fails ⟨t, trans xu ut, boundFromPair le trans width xu xv
      ⟨huv, hvu⟩ ut vt⟩

/-- Once a spinal chain enters a principal upper cone that is itself
    a chain, it contains every point of that cone above the entry. -/
theorem terminalTailSelected {P : Type u} (le : P → P → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z) (selected : P → Prop)
    (chain : ∀ s t, selected s → selected t → le s t ∨ le t s)
    (rep : P → P) (chosen : ∀ z, selected (rep z))
    (fiber : ∀ z, rep z = z ∨ Inc le (rep z) z)
    (p : P) (sp : selected p)
    (cone : ∀ u v, le p u → le p v → le u v ∨ le v u) :
    ∀ z, le p z → selected z := by
  intro z pz
  cases fiber z with
  | inl eq => exact eq ▸ chosen z
  | inr h =>
    cases chain (rep z) p (chosen z) sp with
    | inl rp => exact False.elim (h.1 (trans rp pz))
    | inr pr =>
      cases cone (rep z) z pr pz with
      | inl rz => exact False.elim (h.1 rz)
      | inr zr => exact False.elim (h.2 zr)

end Fishbone.CrossedIdeal
