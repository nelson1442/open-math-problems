import PaidFlux
namespace PaidBirth
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidProfile PaidFlux
open PaidTerminal (total allZero)
open scoped Classical

variable {m k i n a b : Nat} {S T : Conf} {l : Bool} {x t j : Int} {Q : Clock}
  {es fs : List Event}

theorem mass_ge (n : Nat) (S : Conf) (j : Int) : 0≤mass n S j := by
  rw [← allZero n]
  apply sum_mono
  intro _ _
  unfold atSite; omega

theorem D_bounds (m k : Nat) (l : Bool) (h : k≤2*m+1) :
    0≤D m k l ∧ D m k l≤m := by
  have z := rank_ok (2*m+1) k l h
  unfold D; omega

theorem neighbor (p : Valid m S Q) (l : Bool) (x : Int)
    (a : 1≤x) (b : debt m l Q (x-1)<0) : debt m l Q x≤debt m l Q (x-1)+2 := by
  have z := p.slope (site m l (x-1)) (site m l x)
    (by unfold adj site; cases l <;> simp <;> omega)
    (by rw [site_shape _ _ (by omega)]; unfold debt at b; omega)
  unfold debt; omega

/-- An outward-site firing can never create a surplus, even if the
    outer median endpoint is exactly one site beyond the gap. -/
theorem no_outer (p : Schedule m S Q es) (u : Legal (2*m+1) (site m l x) S T a b)
    (q : Schedule m T (drop Q (site m l x)) fs) (h : k≤2*m+1) :
    ¬ Surplus m k l T (drop Q (site m l x)) x := by
  intro s
  have no := hole q h s (in_bound u l) (emit u).1
  have lt := (saturation q h s).2.2.2
  by_cases z : x+1<D m k l
  · exact no (inner_low u (all_low q h s (by omega) z (out_bound u l) (emit u).2))
  · have eq := foot q h s
    rw [show D m k l=x+1 by omega,drop_debt,if_neg (by omega)] at eq
    have v := s.outer
    rw [drop_debt,if_pos rfl] at v
    have nz := s.pos
    have hi := D_bounds m k l h
    have zz := outward_debt p.valid l (x:=x+1) (t:=x+1+1) (by omega) (by omega) (by omega)
    have f := second p.valid l (x:=x+1) (by omega) (by omega)
    rw [show x+1-1=x by omega] at f
    have w := mass_ge (2*m+1) S (site m l (x+1))
    omega

/-- If a surplus at t+1 appears on an inner core shot at t≥1, a
    preceding one-unit-or-larger excess must already exist at t. -/
theorem inner_transfer (p : Schedule m S Q es) (u : Legal (2*m+1) (site m l t) S T a b)
    (q : Schedule m T (drop Q (site m l t)) fs) (h : k≤2*m+1) (pos : 1≤t)
    (s : Surplus m k l T (drop Q (site m l t)) (t+1)) :
    debt m l Q t=1 ∧ -1≤debt m l Q (t-1) ∧ debt m l Q (t-1)≤0 ∧
    D m k l-t+2≤ray m k l S t := by
  have v := s.outer
  have w := s.inner
  rw [drop_debt,if_neg (by omega)] at v
  rw [show t+1-1=t by omega,drop_debt,if_pos rfl] at w
  have lt := (saturation q h s).2.2.2
  have hi := D_bounds m k l h
  have z := second p.valid l (x:=t) pos (by omega)
  have r := has_pair u
  have y := neighbor p.valid l t pos
  have j := all_low q h s (Int.le_refl _) lt (out_bound u l) (emit u).2
  have e := right_le u k
  rw [bit,if_neg (by exact fun h => h j)] at e
  have rp := s.pop
  omega

#print axioms no_outer
#print axioms inner_transfer
end PaidBirth
