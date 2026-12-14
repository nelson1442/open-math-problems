import PaidSpark
namespace PaidBirthplace
open PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

structure Source (m : Nat) (c : Checkpoint) : Prop where
  schedule : Schedule m c.pos c.rem c.past
  at_zero : c.rem m=m
  before : ∃ S Q es e, Schedule m S Q es ∧ Legal (2*m+1) e.site S c.pos e.low e.high ∧
    Admits m Q es e ∧ Before e es ∧ e.site=m ∧ c.rem=drop Q e.site

theorem core (p : Schedule m S Q es) (hm : 2≤m) (g : Q m=m) :
    ∃ c, Source m c ∧ Run m c.pos c.rem S Q := by
  induction p with
  | start =>
    have w := tri_up ((m:Int)-1) (by omega)
    rw [show (m:Int)-1+1=m by omega] at w
    have q := (tri_bound ((m:Int)-1)).2
    unfold initial width at g
    rw [show min (m:Int) (2*(m:Int)-m)=m by omega] at g
    omega
  | @next S T Q es e p u a b ih =>
    by_cases eq : e.site=m
    · exact ⟨⟨T,drop Q e.site,e::es⟩,⟨Schedule.next e p u a b,g,S,Q,es,e,p,u,a,b,eq,rfl⟩,.nil⟩
    obtain ⟨x,z,w⟩ := ih (by unfold drop at g; omega)
    exact ⟨x,z,w.trans (.cons e p u a b .nil)⟩

theorem origin (p : Chain m C) (hm : 2≤m) :
    ∃ c, Source m c ∧ Run m c.pos c.rem (C m).pos (C m).rem := by
  have q := p.cut (r:=m) (by omega) (by omega)
  exact core (Cut.schedule q) hm (Cut.ready q (by unfold width; omega))

theorem center_site (m : Nat) (l : Bool) : site m l 0=m := by cases l <;> simp [site]

theorem mass_one (q : Schedule m S Q es) (h : k≤2*m+1)
    (v : Surplus m k l S Q 2) : debt m l Q 0≤0 := by
  have t := v.inner
  have z := v.outer
  have u := D_bounds m k l h
  have a := v.span
  have n := second q.valid l (x:=1) (by omega) (by omega)
  have g := mass_ge (2*m+1) S (site m l 1)
  rw [show (1:Int)-1=0 by omega,show (1:Int)+1=2 by omega] at n
  rw [show (2:Int)-1=1 by omega] at t
  omega

theorem Source.above (w : Source m c) (h : k≤2*m+1) (sm : D m k l<m) :
    Above m k l c.pos c.rem 1 := by
  obtain ⟨S,Q,es,e,p,u,a,b,d,z⟩ := w.before
  have g := w.at_zero
  rw [z,d] at g
  have u0 : debt m l Q 0=1 := by unfold debt; rw [center_site]; unfold drop at g; omega
  have prev : Above m k l S Q 1 := by
    rcases history p h sm (show (0:Int)<1 by omega) with q|⟨_,_,_,v,y,r⟩
    · exact q
    have i := r.mono (site m l 0)
    have m1 := mass_one v h y
    unfold debt at *; omega
  rw [z]
  rcases step_above p u a b h sm (by omega) prev with q|⟨j,s⟩
  · exact q
  have t := s.inner
  rw [show (1:Int)+1-1=1 by omega] at t
  have e1 : site m l 1≠e.site := by rw [d]; cases l <;> simp [site] <;> omega
  unfold debt drop at *; omega

theorem Source.crown (w : Source m c) (h : k≤2*m+1) (o : rank (2*m+1) k l=2*D m k l+1)
    (v : Surplus m k l c.pos c.rem 1) : Crown m k l c.pos c.rem 1 (-1) := by
  obtain ⟨S,Q,es,e,p,u,_,_,d,_⟩ := w.before
  have leg : Legal (2*m+1) (site m l 0) S c.pos e.low e.high := by rw [center_site,← d]; exact u
  obtain ⟨i,j⟩ := emit leg
  rw [show (0:Int)-1= -1 by omega] at i
  rw [show (0:Int)+1=1 by omega] at j
  have lo := inner_low leg (all_low w.schedule h v (Int.le_refl _) (saturation w.schedule h v).2.2.2
    (out_bound leg l) j)
  have t := ray_drop (in_bound leg l) i lo
  rw [show (-1:Int)+1=0 by omega] at t
  have a := ground h o v
  have b := a.past 0 (by omega) (by omega)
  exact wide_lock a (by omega)

theorem unique_ground (w : Source m c) (h : k≤2*m+1) (h' : K≤2*m+1)
    (o : rank (2*m+1) k l=2*D m k l+1) (o' : rank (2*m+1) K l=2*D m K l+1)
    (v : Surplus m k l c.pos c.rem 1) (u : Surplus m K l c.pos c.rem 1) : k=K := by
  have y := PaidSpark.unique w.schedule (w.crown h o v) h' u
  have z := PaidSpark.unique w.schedule (w.crown h' o' u) h v
  have eq : rank (2*m+1) k l=rank (2*m+1) K l := by omega
  cases l <;> simp [rank] at eq <;> omega

#print axioms origin
#print axioms Source.above
#print axioms Source.crown
#print axioms unique_ground
end PaidBirthplace
