import PaidOrigin
namespace PaidDoor
open PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

/-- Use the same last core at the origin and the same following
    two events when comparing different thresholds. -/
structure Door (m : Nat) (C : Track) (l : Bool) where
  A : Checkpoint
  i : Nat
  j : Nat
  E : Event
  X : Conf
  pos : 0<m
  window : Interval m m (C m) A (C ((m:Int)-1))
  pend : debt m l (C m).rem 1=1
  central : Legal (2*m+1) (site m l 0) (C m).pos A.pos i j
  eq : A.rem=drop (C m).rem (site m l 0)
  turn : E.site=site m l 1
  core : Legal (2*m+1) E.site A.pos X E.low E.high
  adm : Admits m A.rem A.past E
  before : Before E A.past
  later : Run m X (drop A.rem E.site) (C ((m:Int)-1)).pos (C ((m:Int)-1)).rem

def Door.postclock (g : Door m C l) := drop g.A.rem g.E.site

theorem z_center (u : Chain m C) (l : Bool) : debt m l (C m).rem 0=0 := by
  have q := Cut.ready (u.cut (r:=m) (by omega) (by omega)) (i:=m) (by unfold width; omega)
  unfold debt; rw [center_site]; omega

theorem z_end (u : Chain m C) (hm : 0<m) (l : Bool) :
    debt m l (C ((m:Int)-1)).rem 0= -1 ∧ debt m l (C ((m:Int)-1)).rem 1=0 := by
  have t := u.cut (r:=((m:Int)-1)) (by omega) (by omega)
  have q := Cut.ready t (i:=m) (by unfold width; omega)
  have v := Cut.ready t (i:=site m l 1) (by rw [site_shape _ _ (by omega)]; omega)
  unfold debt; rw [center_site]; omega

theorem door (u : Chain m C) (hm : 0<m) (l : Bool) :
    debt m l (C m).rem 1=0 ∨ Nonempty (Door m C l) := by
  obtain ⟨a,w⟩ := u.step m (by omega) (by omega)
  have y := (geometry w.enter w.exit w.wave w.batch (by omega)).2
    (site m l 1) (site_shape _ _ (by omega))
  by_cases e : debt m l (C m).rem 1=0
  · exact Or.inl e
  have z : debt m l (C m).rem 1=1 := by unfold debt at *; omega
  obtain ⟨i,j,F,X,h,f,d,v,o,b,r⟩ := gateway w z
  exact Or.inr ⟨⟨a,i,j,F,X,hm,w,z,h,f,d,v,o,b,r⟩⟩

variable (g : Door m C l)

theorem scheduled {S T : Conf} {Q R : Clock} {es fs : List Event} {t : Int}
    (u : Slice m t S Q es T R fs) (p : Schedule m S Q es) :
    Schedule m T R fs := by
  induction u with
  | nil => exact p
  | cons e _ v a b _ _ ih => exact ih (.next e p v a b)

theorem Door.mid : Schedule m g.A.pos g.A.rem g.A.past :=
  scheduled g.window.wave (Cut.schedule g.window.enter)

theorem Door.last : Schedule m g.X g.postclock (g.E::g.A.past) :=
  Schedule.next g.E g.mid g.core g.adm g.before

theorem Door.opened : Legal (2*m+1) (site m l 1) g.A.pos g.X g.E.low g.E.high := by
  rw [← g.turn]; exact g.core

theorem Door.clocks :
    debt m l g.A.rem 0= -1 ∧ debt m l g.A.rem 1=1 ∧
    debt m l g.postclock 0= -1 ∧ debt m l g.postclock 1=0 := by
  have w := Cut.ready g.window.enter (i:=m) (by unfold width; omega)
  have h : debt m l (C m).rem 0=0 := by unfold debt; rw [center_site]; omega
  have a := g.pend
  unfold Door.postclock; rw [g.turn,g.eq]; simp [drop_debt,h,a]

theorem Door.cross (h : k≤2*m+1) (sm : D m k l<m)
    (z : PaidWall.Wall m k l (C m).pos (C m).rem)
    (b : ¬Above m k l (C ((m:Int)-1)).pos (C ((m:Int)-1)).rem 1) :
    Surplus m k l g.X g.postclock 2 := by
  have v : Above m k l (C m).pos (C m).rem 1 := fun y a => z y (by omega)
  have y : Above m k l g.A.pos g.A.rem 1 := by
    rcases run_above (of_slice g.window.wave) h sm (by omega) v with q|⟨_,_,_,_,_,s,_,t⟩
    · exact q
    have d := s.inner
    rw [show (1:Int)+1-1=1 by omega] at d
    have f := t.mono (site m l 1)
    have r := g.clocks.2.1
    unfold debt at *; omega
  rcases step_above g.mid g.core g.adm g.before h sm (by omega) y with u|⟨_,w⟩
  · rcases run_above g.later h sm (by omega) u with f|⟨d,_⟩
    · exact (b f).elim
    · have q := g.clocks.2.2.2
      unfold Door.postclock at q; omega
  · exact w

def Alert (m k : Nat) (l : Bool) (C : Track) :=
  ¬Above m k l (C ((m:Int)-1)).pos (C ((m:Int)-1)).rem 1

theorem odd_import (u : Chain m C) (s : occurs m C e) (a : isC m C e) (v : Record m C e k) :
    Alert m k e.left C ∧ rank (2*m+1) k e.left=2*D m k e.left+1 ∧
    2≤D m k e.left ∧ D m k e.left<m := by
  have lo := s.1
  have hi := s.2.2
  rw [a.1] at hi
  simp only [Bool.false_eq_true,if_false] at hi
  obtain ⟨z,y,b⟩ := c_record u s a v
  have t := z.span
  refine ⟨?_,y,by omega,b⟩
  intro w
  have p := of_chain u (t:=e.r) (r:=(m:Int)-1) (by omega) (by omega) (by omega)
  rcases run_above p v.1 b (by omega) w with g|⟨x,_⟩
  · have i := z.inner
    have d := g _ (by omega) t z.outer (by omega) (by omega)
    have r := z.pop; omega
  · have n := (z_end u (by omega) e.left).2; omega

theorem complete_origin (u : Chain m C) (q : Source m c)
    (r : Run m c.pos c.rem (C m).pos (C m).rem)
    (h : k≤2*m+1) (sm : D m k l<m) (d : debt m l (C m).rem 1=0)
    (a : Alert m k l C) : Surplus m k l c.pos c.rem 1 := by
  rcases old_arm q r h sm (z_center u l) with z|z
  · exact z
  have hm := D_bounds m k l h
  have p := of_chain u (t:=(m:Int)-1) (r:=m) (by omega) (by omega) (by omega)
  have v : Above m k l (C m).pos (C m).rem 1 := fun y b => z y (by omega)
  rcases run_above p h sm (by omega) v with w|⟨x,_⟩
  · exact (a w).elim
  · omega

#print axioms odd_import
#print axioms complete_origin
#print axioms door
#print axioms Door.last
#print axioms Door.cross
end PaidDoor
