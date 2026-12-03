import Lean

namespace Fishbone.CapRanks

/-- An ascending sequence of n elements ending at x. -/
inductive Ending {E : Type u} (lt : E → E → Prop) : Nat → E → Prop where
  | one (x : E) : Ending lt 1 x
  | step {n : Nat} {x y : E} : Ending lt n x → lt x y → Ending lt (n+1) y

private theorem boundedGreatest (p : Nat → Prop) (b : Nat)
    (nonempty : ∃ n, p n) (bound : ∀ n, p n → n ≤ b) :
    ∃ m, p m ∧ ∀ n, p n → n ≤ m := by
  induction b with
  | zero =>
    let ⟨n, hn⟩ := nonempty
    have heq := Nat.eq_zero_of_le_zero (bound n hn)
    exact ⟨0, heq ▸ hn, bound⟩
  | succ b ih =>
    by_cases last : p (Nat.succ b)
    · exact ⟨_, last, bound⟩
    · apply ih
      intro n hn
      apply Nat.le_of_lt_succ
      exact Nat.lt_of_le_of_ne (bound n hn) (fun eq => last (eq ▸ hn))

/-- Deadlines admit ascending positive slot ranks precisely when all
    ascending chains ending at each element fit its available slots. -/
theorem ranksIffChainsFit {E : Type u} (lt : E → E → Prop)
    (available : E → Nat) :
    (∃ f : E → Nat, (∀ x, 1 ≤ f x ∧ f x ≤ available x) ∧
      ∀ x y, lt x y → f x < f y) ↔
    (∀ n x, Ending lt n x → n ≤ available x) := by
  constructor
  · intro witness n x seq
    let ⟨f, bounds, increasing⟩ := witness
    have fits : n ≤ f x := by
      induction seq with
      | one x => exact (bounds x).1
      | step _ edge ih =>
        exact Nat.le_trans (Nat.succ_le_succ ih) (increasing _ _ edge)
    exact Nat.le_trans fits (bounds x).2
  · intro fits
    have greatest (x : E) := boundedGreatest (fun n => Ending lt n x)
      (available x) ⟨1, Ending.one x⟩ (fun n => fits n x)
    let f (x : E) := Classical.choose (greatest x)
    have spec (x : E) : Ending lt (f x) x ∧ ∀ n, Ending lt n x → n ≤ f x :=
      Classical.choose_spec (greatest x)
    refine ⟨f, fun x => ⟨(spec x).2 1 (Ending.one x), fits _ x (spec x).1⟩, ?_⟩
    intro x y edge
    exact (spec y).2 _ (Ending.step (spec x).1 edge)

end Fishbone.CapRanks
