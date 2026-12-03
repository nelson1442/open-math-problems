import Lean

namespace Fishbone.TwoLaterChains

def Inc {P : Type u} (le : P → P → Prop) (x y : P) : Prop :=
  ¬ le x y ∧ ¬ le y x

def WidthThree {P : Type u} (le : P → P → Prop) : Prop :=
  ∀ w x y z, Inc le w x → Inc le w y → Inc le w z →
    Inc le x y → Inc le x z → Inc le y z → False

/-- A borrower incomparable with arbitrarily late old slots, but not
    above b, forces the high-deadline caps above b to be a chain. -/
theorem highCapsTotal {P : Type u} (le : P → P → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (width : WidthThree le) (a : Nat → P) (cap : P → Prop) (d : P → Nat)
    (before : ∀ p, cap p → ∀ i, i < d p → Inc le (a i) p)
    (after : ∀ p, cap p → ∀ i, d p ≤ i → le p (a i))
    (b y : P) (miss : ¬ le b y)
    (witness : ∀ k, ∃ i, k ≤ i ∧ Inc le y (a i)) (k : Nat) :
    ∃ j, k ≤ j ∧ ∀ p q, cap p → cap q → le b p → le b q →
      j < d p → j < d q → le p q ∨ le q p := by
  let ⟨j, hj, hya⟩ := witness k
  have separated (p : P) (hp : cap p) (hbp : le b p) : Inc le y p := by
    let ⟨i, hi, hyi⟩ := witness (d p)
    exact ⟨fun hyp => hyi.1 (trans hyp (after p hp i hi)),
      fun hpy => miss (trans hbp hpy)⟩
  refine ⟨j, hj, ?_⟩
  intro p q hp hq hbp hbq hdp hdq
  by_cases hpq : le p q
  · exact Or.inl hpq
  · apply Or.inr
    exact Classical.byContradiction (fun hqp =>
      width y (a j) p q hya (separated p hp hbp) (separated q hq hbq)
        (before p hp j hdp) (before q hq j hdq) ⟨hpq, hqp⟩)

/-- Failing to dominate the cap chain supplies incomparable witnesses
    beyond every finite index, rather than a single incomparable point. -/
theorem incomparableTail {P : Type u} (le : P → P → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (r : Nat → P) (ascending : ∀ i j, i ≤ j → le (r i) (r j))
    (y : P) (noReverse : ∀ j, ¬ le y (r j))
    (miss : ¬ ∀ i, le (r i) y) :
    ∃ n, ∀ j, n ≤ j → Inc le y (r j) := by
  apply Classical.byContradiction
  intro noTail
  apply miss
  intro n
  apply Classical.byContradiction
  intro missing
  exact noTail ⟨n, fun j hnj =>
    ⟨noReverse j, fun hjy => missing (trans (ascending n j hnj) hjy)⟩⟩

end Fishbone.TwoLaterChains
