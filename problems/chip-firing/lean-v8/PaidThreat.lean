import PaidConflict
namespace PaidThreat
open PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

structure Threat (m k : Nat) (l : Bool) (C : Track) : Prop where
  bound : k≤2*m+1
  odd : rank (2*m+1) k l=2*D m k l+1
  lower : 2≤D m k l
  upper : D m k l<m
  alarm : Alert m k l C

theorem threatened (u : Chain m C) (s : occurs m C e) (b : isC m C e)
    (v : Record m C e k) : Threat m k e.left C := by
  obtain ⟨a,x,y,z⟩ := odd_import u s b v
  exact ⟨v.1,x,y,z,a⟩

theorem Threat.pending_source (v : Threat m k l C) (g : Door m C l)
    (q : Source m c) (r : Run m c.pos c.rem (C m).pos (C m).rem) :
    Surplus m k l c.pos c.rem 1 ∨ Exceptional g k := by
  rcases old_arm q r v.bound v.upper (prev g) with x|y
  · exact Or.inl x
  exact Or.inr ⟨v.bound,v.odd,y,g.cross v.bound v.upper y v.alarm⟩

theorem unique (u : Chain m C) (v : Threat m k l C) (w : Threat m K l C) : k=K := by
  have lo := v.lower
  have hi := v.upper
  obtain ⟨c,q,r⟩ := origin u (by omega)
  have g0 := unique_ground q v.bound w.bound v.odd w.odd
  rcases door u (by omega) l with y|gf
  · exact g0 (complete_origin u q r v.bound v.upper y v.alarm)
      (complete_origin u q r w.bound w.upper y w.alarm)
  let g := Classical.choice gf
  rcases v.pending_source g q r with a|a <;>rcases w.pending_source g q r with b|b
  · exact g0 a b
  · exact (cannot_mix g v.bound (frozen_start g r a) b).elim
  · exact (cannot_mix g w.bound (frozen_start g r b) a).elim
  · exact a.unique b

theorem hold (u : Chain m C) (hm : 0<m) (g : Door m C l) (w : Dry m K l g.X 1) :
    Dry m K l (C ((m:Int)-1)).pos 1 := by
  apply g.later.dry _ w
  have z := (z_end u hm l).2
  have y := g.clocks.2.2.2
  unfold debt Door.postclock at *;omega

theorem reserve (u : Chain m C) (v : Threat m k l C) (w : Middle m K l)
    (lt : D m k l<D m K l) : Dry m K l (C ((m:Int)-1)).pos 1 := by
  have lo := v.lower
  have hi := v.upper
  obtain ⟨c,q,r⟩ := origin u (by omega)
  have y := w.2.1
  rcases door u (by omega) l with b|gf
  · have a := complete_origin u q r v.bound v.upper b v.alarm
    have d := (q.crown v.bound v.odd a).dry q.schedule w.1 lt (by omega)
    rw [show (1:Int)-1=0 by omega] at d
    have z := z_center u l
    have du := r.dry (by unfold debt at z;rw [center_site,q.at_zero];rw [center_site] at z;omega) d
    have p := of_chain u (t:=(m:Int)-1) (r:=m) (by omega) (by omega) (by omega)
    have e := (z_end u (by omega) l).2
    exact p.dry (by unfold debt at b e;omega) (du.weaker (by omega))
  let g := Classical.choice gf
  apply hold u (by omega) g
  rcases v.pending_source g q r with a|a
  · have s := ground v.bound v.odd (frozen_start g r a)
    have b := Cut.schedule g.window.enter
    have d := s.dry b w.1 lt (by omega)
    have e := PaidSpark.strict s b w.1 lt (by omega)
    have h : Dry m K l g.A.pos 1 := (d.weaker (by omega)).off g.central
      (by unfold site;split <;>omega)
    apply h.keep g.opened
    intro _ _ _
    rw [delta g.central]
    have j := g.pend
    simp only [show ¬(1:Int)<0 by omega,show ¬(1:Int)≤0 by omega,and_false,if_false];omega
  · have d := a.crown.dry g.last w.1 lt (by omega)
    exact d.weaker (by omega)

#print axioms unique
#print axioms reserve
end PaidThreat
