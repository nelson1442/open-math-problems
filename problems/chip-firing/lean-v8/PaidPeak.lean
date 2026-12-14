import PaidStack
namespace PaidPeak
open PaidTerminal PaidPhysical PaidSwitch PaidNormalize PaidClock PaidMass PaidHalt PaidStack

variable {m n : Nat} {S T : Conf} {i j : Int} {R : Clock}

/-- Off the center no extra stationary chip is present. -/
theorem force_arm (v : Valid m S R) (a : S (2*m)=m) (h : Halted (2*m) S)
    (lo : 0≤i) (hi : i≤2*(m:Int)) (ne : i≠m) :
    2*R i ≤ R (i-1)+R (i+1) := by
  have c := v.occ i
  have d := h i
  unfold mass at c d
  rw [total,force,stable,if_pos ⟨lo,hi⟩] at c
  rw [atSite,a,if_neg (Ne.symm ne)] at c
  omega

theorem up (v : Valid m S R) (a : S (2*m)=m) (h : Halted (2*m) S)
    (lo : 0≤i) (hi : i≤m) : R i=0 ∨ R (i-1)<R i := by
  generalize e : i.toNat=t
  induction t generalizing i with
  | zero => exact Or.inl (v.boundary (by unfold width;omega))
  | succ t ih =>
    have z := ih (i:=i-1) (by omega) (by omega) (by omega)
    have w := force_arm v a h (i:=i-1) (by omega) (by omega) (by omega)
    rw [show i-1+1=i by omega] at w
    have u := v.lo i;omega

theorem down (v : Valid m S R) (a : S (2*m)=m) (h : Halted (2*m) S)
    (lo : (m:Int)≤i) (hi : i≤2*(m:Int)) : R i=0 ∨ R (i+1)<R i := by
  generalize e : (2*(m:Int)-i).toNat=t
  induction t generalizing i with
  | zero => exact Or.inl (v.boundary (by unfold width;omega))
  | succ t ih =>
    have z := ih (i:=i+1) (by omega) (by omega) (by omega)
    have w := force_arm v a h (i:=i+1) (by omega) (by omega) (by omega)
    rw [show i+1-1=i by omega] at w
    have u := v.lo i;omega

theorem frozen_halts (v : Valid m S R) (a : S (2*m)=m) (h : Halted (2*m) S) :
    Halted (2*m+1) S := by
  intro i
  have d := h i
  by_cases e : i=m
  · subst i
    have x := up v a h (i:=m) (by omega) (by omega)
    have y := down v a h (i:=m) (by omega) (by omega)
    have p := v.lo ((m:Int)-1)
    have q := v.lo ((m:Int)+1)
    have c := v.occ m
    rw [force,stable,if_pos (by omega)] at c
    unfold mass at d c ⊢
    rw [total,atSite,a,if_pos rfl] at c ⊢;omega
  unfold mass at d ⊢
  rw [total,atSite,a,if_neg (Ne.symm e)];omega

def potential (m : Nat) (R : Clock) := total (2*m+1) (fun i => R i)

theorem count_nonneg (v : Valid m S R) : 0≤potential m R := by
  have y : total (2*m+1) (fun _ => 0) ≤ potential m R :=
    sum_mono (fun i _ => v.lo _)
  rw [allZero] at y;exact y

theorem count_move (v : Valid m S R) {x y : Nat} (u : Legal (2*m+1) j S T x y) :
    potential m (drop R j)=potential m R-1 := by
  have h := (v.needed u).2
  unfold width at h
  have e : (fun i : Nat => drop R j i)=(fun i : Nat => R i-spike j.toNat 1 i) := by
    funext i;unfold drop spike;omega
  unfold potential;rw [e,minus,one,if_pos (by omega)]

#print axioms frozen_halts
#print axioms count_move
end PaidPeak
