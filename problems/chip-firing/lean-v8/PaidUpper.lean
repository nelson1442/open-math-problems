import PaidWave
namespace PaidUpper
open PaidProfile PaidLineage PaidBudget PaidScan PaidWave PaidTerminal
open scoped Classical

/-- Input at the two gaps immediately after layer 0. -/
def Initial (f : Frame) (m : Nat) (k : Int) (P : Profile) : Prop :=
  Import f (m-1 : Nat) k m m P ∧ Import f (m-1 : Nat) k (m+1) (m+1) P

theorem firstEnv {f : Frame} {m : Nat} {k : Int} {P : Profile}
    (start : Sound f) (free : f.tickets=[])
    (lo : f.a=m) (hi : f.b=m+1) (z : Initial f m k P) :
    Env f (m-1 : Nat) k P := by
  intro j a b
  have nf : ¬ f.r j := by
    intro t
    have h := start.cover j a b t
    rw [free] at h
    contradiction
  have dz : dir f j = 0 := by simp [dir,nf]
  rw [dz]
  rcases (show j=m ∨ j=m+1 by omega) with e|e
  · rw [e]; exact z.1
  · rw [e]; exact z.2

/-- Only actual terminal profile values, not their upper bounds, are required.
    At each threshold k, the marker and payment data use common endpoints f,g. -/
def Ledger (π : Nat → Nat) (m d : Nat) (f g : Frame) : Prop :=
  ∀ k : Nat, k ≤ 2*m+1 → ∃ P W : Profile,
    Initial f m k P ∧ Trace f k P g (m-1) d 0 W ∧
    ∀ j : Nat, 0 < j → j < 2*m+1 → W j = phi π j k

theorem derived {π : Nat → Nat} {m d : Nat} {f g : Frame}
    (start : Sound f) (free : f.tickets=[])
    (lo : f.a=m) (hi : f.b=m+1) (ledger : Ledger π m d f g) {k : Nat}
    (hk : k ≤ 2*m+1) :
    Run f g (m-1) d ∧ ∀ j : Nat, 0 < j → j < 2*m+1 →
      phi π j k ≤ cap (dir g) g.G j k := by
  obtain ⟨P,W,z,u,terminal⟩ := ledger k hk
  obtain ⟨run,env⟩ := u.propagate start (by simpa using firstEnv start free lo hi z)
  obtain ⟨_,_,_,a,b⟩ := run.sound start
  refine ⟨run,?_⟩
  intro j hj h
  have t := env j (by omega) (by omega)
  rw [terminal j hj h] at t
  simpa only [Int.sub_zero,roof,bit,cap,paid] using t

/-- Conditional upper theorem: the full numerical statement, assuming the
    chronological reduction and boundary imports. No terminal cap, final
    rank order, final sign order or bound on paid positions is assumed. -/
theorem from_ledger {π : Nat → Nat} {m d : Nat} {f g : Frame}
    (start : Sound f) (free : f.tickets=[]) (lo : f.a=m) (hi : f.b=m+1)
    (hm : 0<m) (perm : IsPermutation π (2*m+1)) (ledger : Ledger π m d f g) :
    inversions π (2*m+1) ≤ d+1 ∧ inversions π (2*m+1) ≤ m := by
  have run := (derived start free lo hi ledger (k:=0) (by omega)).1
  apply conditional_upper start free hm run perm
  intro j k hj hk
  by_cases zero : j=0
  · subst j
    have t : count π 0 k=0 := rfl
    unfold phi cap
    omega
  by_cases full : j=2*m+1
  · subst j
    have t := whole perm hk
    unfold phi cap
    omega
  exact (derived start free lo hi ledger hk).2 j (by omega) (by omega)

#print axioms firstEnv
#print axioms derived
#print axioms from_ledger
end PaidUpper
