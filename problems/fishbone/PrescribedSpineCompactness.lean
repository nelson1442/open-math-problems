import Lean

namespace Fishbone.PrescribedSpine

/-- Each landed demand can be inserted for at most two further ordinary
    deletions. Pending demands consume two budget units apiece. -/
theorem weightedBudget {State : Type} (good : Nat → State → Prop)
    (cost : State → Nat) (empty : State) (base : good 0 empty)
    (costZero : cost empty = 0) (landed pending : Nat)
    (insert : ∀ k, k < landed → ∀ D, good k D →
      ∃ D', good (k+1) D' ∧ cost D' ≤ cost D + 2) :
    ∃ D, good landed D ∧ cost D + 2*pending ≤ 2*(landed + pending) := by
  have stages : ∀ k, k ≤ landed → ∃ D, good k D ∧ cost D ≤ 2*k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨empty, base, by simp [costZero]⟩
    | succ k ih =>
      intro hk
      let ⟨D, ok, hc⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
      let ⟨D', next, hc'⟩ := insert k hk D ok
      exact ⟨D', next, Nat.le_trans hc' (Nat.add_le_add_right hc 2)⟩
  let ⟨D, ok, hc⟩ := stages landed (Nat.le_refl _)
  refine ⟨D, ok, ?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add_right hc _

/-- A backward repair re-ranks its prefix, keeps its set of landed demands,
    and keeps the old row for every point still outside. -/
theorem repairPreservesDemandOrder {Point : Type} (before : Point → Point → Prop)
    (demand : Point → Prop) (oldRow newRow : Point → Nat) (cut : Nat)
    (oldOrder : ∀ x h, demand h → before x h → oldRow x ≤ oldRow h)
    (sameDemands : ∀ h, demand h → (newRow h ≤ cut ↔ oldRow h ≤ cut))
    (outsideStable : ∀ x, cut < newRow x → newRow x = oldRow x)
    (ranked : ∀ x h, demand h → before x h → newRow x ≤ cut →
      newRow h ≤ cut → newRow x ≤ newRow h) :
    ∀ x h, demand h → before x h → newRow x ≤ newRow h := by
  intro x h dh xh
  by_cases xIn : newRow x ≤ cut
  · by_cases hIn : newRow h ≤ cut
    · exact ranked x h dh xh xIn hIn
    · exact Nat.le_trans xIn (Nat.le_of_lt (Nat.gt_of_not_le hIn))
  · have xStable := outsideStable x (Nat.gt_of_not_le xIn)
    by_cases hIn : newRow h ≤ cut
    · have oldXIn := Nat.le_trans (oldOrder x h dh xh) ((sameDemands h dh).mp hIn)
      exact False.elim (xIn (xStable.symm ▸ oldXIn))
    · rw [xStable, outsideStable h (Nat.gt_of_not_le hIn)]
      exact oldOrder x h dh xh

end Fishbone.PrescribedSpine
