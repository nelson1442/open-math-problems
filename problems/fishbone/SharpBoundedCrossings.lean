import Lean

namespace Fishbone.SharpCrossings

/-- Interpret a state as a subset of the allowed deletions Y, `size` as
    cardinality, and `height j D` as the height of U_j after deleting D.
    The two-point deletion lemma is the hypothesis `drop`. -/
theorem nestedDeletionBound {State : Type} (empty full : State)
    (size : State → Nat) (height : Nat → State → Nat)
    (enlarges : State → State → Prop)
    (N d : Nat) (emptySize : size empty = 0) (initial : height 0 empty ≤ N)
    (nested : ∀ j D, height (j+1) D ≤ height j D)
    (decreasing : ∀ {D D'}, enlarges D D' → ∀ j, height j D' ≤ height j D)
    (fullWorks : ∀ j, j ≤ d → height j full + j ≤ N)
    (drop : ∀ j D, height j full < height j D →
      ∃ D', enlarges D D' ∧ size D' ≤ size D + 2 ∧ height j D' < height j D) :
    ∃ D, size D ≤ 2*d ∧ ∀ j, j ≤ d → height j D + j ≤ N := by
  have stage : ∀ k, k ≤ d →
      ∃ D, size D ≤ 2*k ∧ ∀ j, j ≤ k → height j D + j ≤ N := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨empty, ?_, ?_⟩
      · simp [emptySize]
      · intro j hj
        cases Nat.eq_zero_of_le_zero hj
        exact initial
    | succ k ih =>
      intro hk
      let ⟨D, budget, old⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
      have near := Nat.le_trans (Nat.add_le_add_right (nested k D) k)
        (old k (Nat.le_refl _))
      by_cases doneNow : height (k+1) D + (k+1) ≤ N
      · refine ⟨D, Nat.le_trans budget (Nat.mul_le_mul_left 2 (Nat.le_succ k)), ?_⟩
        intro j hj
        by_cases eq : j = k+1
        · exact eq ▸ doneNow
        · exact old j (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj eq))
      · have strict := Nat.lt_of_le_of_lt (fullWorks (k+1) hk)
            (Nat.gt_of_not_le doneNow)
        have canDrop : height (k+1) full < height (k+1) D := by
          apply Nat.gt_of_not_le
          intro rev
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le strict (Nat.add_le_add_right rev (k+1)))
        let ⟨D', grows, cost, smaller⟩ := drop (k+1) D canDrop
        refine ⟨D', ?_, ?_⟩
        · exact Nat.le_trans cost (Nat.add_le_add_right budget 2)
        · intro j hj
          by_cases eq : j = k+1
          · subst j
            have reduced := Nat.add_le_add_right smaller k
            rw [Nat.succ_add] at reduced
            exact Nat.le_trans reduced near
          · exact Nat.le_trans (Nat.add_le_add_right (decreasing grows j) j)
              (old j (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj eq)))
  exact stage d (Nat.le_refl d)

end Fishbone.SharpCrossings
