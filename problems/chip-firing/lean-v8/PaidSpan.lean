import PaidStrict
namespace PaidSpan
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven
open PaidProfile (bit)
open scoped Classical

/-- A contiguous segment with every event checked against its actual
    normalized prefix. No reconstructed or hypothetical firing order. -/
inductive Run (m : Nat) : Conf → Clock → Conf → Clock → Prop
  | nil {S R} : Run m S R S R
  | cons {S R es X T Q} (e : Event) :
      Schedule m S R es → Legal (2*m+1) e.site S X e.low e.high →
      Admits m R es e → Before e es →
      Run m X (drop R e.site) T Q → Run m S R T Q

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e : Event}

theorem Run.trans (w : Run m S Q T R) (v : Run m T R U J) :
    Run m S Q U J := by
  induction w with
  | nil => exact v
  | cons e q u ad s _ ih => exact .cons e q u ad s (ih v)

theorem Run.mono (w : Run m S Q T R) (i : Int) : R i≤Q i := by
  induction w with
  | nil => omega
  | cons _ _ _ _ _ _ ih => unfold drop at ih; omega

theorem of_slice (u : Slice m t S Q es T R fs) : Run m S Q T R := by
  induction u with
  | nil => exact .nil
  | cons e q u ad b _ _ ih => exact .cons e q u ad b ih

theorem of_interval (u : Interval m r c a b) : Run m c.pos c.rem b.pos b.rem :=
  (of_slice u.wave).trans (of_slice u.batch)

theorem of_chain (u : Chain m C) (i : 0≤t) (j : t≤r) (v : r≤m) :
    Run m (C r).pos (C r).rem (C t).pos (C t).rem := by
  apply step_right (P:=fun y => Run m (C r).pos (C r).rem (C y).pos (C y).rem)
    j (.nil)
  intro x a b ih
  obtain ⟨_,z⟩ := u.step x (by omega) (by omega)
  exact ih.trans (of_interval z)

theorem Run.dry (w : Run m S Q T R)
    (z : R (site m l x)=Q (site m l x)) (g : Dry m k l S x) : Dry m k l T x := by
  induction w with
  | nil => exact g
  | @cons S Q es X T R e _ u _ _ r ih =>
    have t := r.mono (site m l x)
    have ne : e.site≠site m l x := by intro a; rw [a] at t; unfold drop at t; omega
    exact ih (by unfold drop; omega) (g.off u ne)

theorem Run.ray_fixed (w : Run m S Q T R)
    (z : R (site m l x)=Q (site m l x))
    (v : R (site m l (x-1))=Q (site m l (x-1))) (k : Nat) :
    ray m k l T x = ray m k l S x := by
  induction w with
  | nil => rfl
  | @cons S Q es X T R e _ u _ _ r ih =>
    have t := r.mono (site m l x)
    have a := r.mono (site m l (x-1))
    have ne : e.site≠site m l x := by intro b; rw [b] at t; unfold drop at t; omega
    have nf : e.site≠site m l (x-1) := by intro b; rw [b] at a; unfold drop at a; omega
    rw [ih (by unfold drop; omega) (by unfold drop; omega), PaidIncoming.away u k nf ne]

/-- In an eligible pending sweep which sends a selected chip to p+1,
    the old ray at p+1 must be strictly below d-p-1. -/
theorem light (q : Schedule m S Q es) (u : Legal (2*m+1) e.site S T e.low e.high)
    (ad : Admits m Q es e) (b : Before e es) (eq : e.site=site m l p)
    (h : k≤2*m+1) (v : PaidStrict.Eligible m k l p) (z : p<m)
    (d : Q (site m l p)=m-p) (f : Q (site m l (p+1))=m-p)
    (w : Low l k (outer l e.low e.high)) :
    ray m k l S (p+1)<D m k l-1-p := by
  have p1 := v.2.2
  have y := Schedule.next e q u ad b
  have leg : Legal (2*m+1) (site m l p) S T e.low e.high := by rw [← eq]; exact u
  have g := flux leg k (p+1)
  simp only [bit, w, and_true, if_pos (show p=p+1-1 by omega),if_neg
    (show ¬ (p=p+1 ∧ Low l k (inner l e.low e.high)) by omega)] at g
  have a := PaidTilt.empty y l h (t:=p+1)
  have nn : 0≤ray m k l S (p+1) := by
    rw [← PaidTerminal.allZero (2*m+1)]
    apply sum_mono
    intro i _
    omega
  have span : p+1≤D m k l := by omega
  have y1 := PaidWall.even y h v.1 (p+1) (by omega) span
    (by rw [eq,drop_debt,if_neg (by omega)]; unfold debt; omega)
    (by rw [eq,drop_debt,if_pos (by omega),show p+1-1=p by omega]; unfold debt; omega)
    (by rw [eq,drop_debt,if_pos (by omega),show p+1-1=p by omega]; unfold debt; omega)
  have a1 := PaidStrict.bound q u ad b eq h v (by omega) z d f (by omega)
  omega

theorem dry_at_delivery (q : Schedule m S Q es) (u : Legal (2*m+1) e.site S T e.low e.high)
    (ad : Admits m Q es e) (b : Before e es) (eq : e.site=site m l p)
    (h : k≤2*m+1) (v : PaidStrict.Eligible m k l p) (z : p<m)
    (d : Q (site m l p)=m-p) (f : Q (site m l (p+1))=m-p)
    (g : Dry m k l S p) : Dry m k l T p := by
  apply g.keep u
  intro _ a b'
  have w : Low l k (outer l e.low e.high) := by unfold outer; split <;> assumption
  have t := light q u ad b eq h v z d f w
  have defic := g (p+1) (by omega)
  have eqn := PaidEnvelope.slope m k l S (p+1)
  have r := roof_up (D m k l-1) (p+1)
  rw [show p+1-1=p by omega] at eqn r; omega

theorem Run.pending (w : Run m S Q T R) (h : k≤2*m+1)
    (v : PaidStrict.Eligible m k l p) (z : p<m)
    (q1 : Q (site m l p)≤m-p) (q2 : m-p-1≤R (site m l p))
    (r1 : Q (site m l (p+1))=m-p) (r2 : R (site m l (p+1))=m-p)
    (g : Dry m k l S p) : Dry m k l T p := by
  induction w with
  | nil => exact g
  | @cons S Q es X T R e q u ad b r ih =>
    have t := r.mono (site m l p)
    have c := r.mono (site m l (p+1))
    unfold drop at t c
    apply ih (by unfold drop; omega) q2 (by unfold drop; omega) r2
    by_cases a : e.site=site m l p
    · exact dry_at_delivery q u ad b a h v z (by omega) r1 g
    · exact g.off u a

#print axioms of_chain
#print axioms Run.ray_fixed
#print axioms light
#print axioms Run.pending
end PaidSpan
