import PaidShield
namespace PaidPriority
open PaidShield PaidDivider PaidHub PaidPole PaidTwins PaidInterior PaidGlide PaidField PaidOpening PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}
variable {x₀ x₁ i₀ : Nat}

theorem ascend (q : Source m c) (r : Run m c.pos c.rem S Q)
    (h : k≤2*m+1) (sm : D m k l<m) (z : debt m l Q 0=0)
    (a : Surplus m k l S Q x) :
    rank (2*m+1) k l=2*D m k l+1 ∧ Surplus m k l c.pos c.rem 1 := by
  have fail : ¬PaidWall.Wall m k l S Q := by
    intro b
    have u := b x a.pos a.span a.outer (by rw [a.inner];omega) (by rw [a.inner];omega)
    have v := a.pop;omega
  obtain ⟨_,s⟩ := exists_schedule q.schedule r
  have odd : rank (2*m+1) k l=2*D m k l+1 := by
    by_cases e : rank (2*m+1) k l=2*D m k l
    · exact (fail (PaidWall.even s h e)).elim
    unfold D at e ⊢;omega
  exact ⟨odd,(old_arm q r h sm z).resolve_right fail⟩

theorem pending (u : Chain m C) (v : Threat m K l C) (g : Door m C l)
    (h : k≤2*m+1) (lt : rank (2*m+1) k l<rank (2*m+1) K l)
    (a : High m k l (C m).pos (C m).rem) : False := by
  have lo := v.lower
  have hi := v.upper
  have sz : D m k l<m := by unfold D at hi ⊢;omega
  obtain ⟨c,q,r⟩ := origin u (by omega)
  have p := g.pend
  have b := (u.cut (r:=m) (by omega) (by omega)).schedule
  have z := z_center u l
  have t := bounds b h z
  unfold High at a
  have d : 1≤D m k l := by
    by_cases w : D m k l<1
    · have n := PaidTilt.empty b l h w
      have t := D_bounds m k l h;omega
    omega
  have s : Surplus m k l (C m).pos (C m).rem 1 :=
    ⟨by omega,d,by simpa using z,p,by omega⟩
  rcases v.pending_source g q r with y|y
  · obtain ⟨o,n⟩ := ascend q r h sz z s
    have e := unique_ground q h v.bound o v.odd n y
    subst k;omega
  · exact cannot_mix g h s y

theorem prior (u : Chain m C) (v : Threat m K l C)
    (z : debt m l (C m).rem 1=0) : Prior m K l (C m).pos (C m).rem 1 := by
  have lo := v.lower
  have hi := v.upper
  have p := (u.cut (r:=m) (by omega) (by omega)).schedule
  rcases history p v.bound v.upper (show (0:Int)<1 by omega) with g|g
  · have y := of_chain u (t:=(m:Int)-1) (r:=m) (by omega) (by omega) (by omega)
    rcases run_above y v.bound v.upper (by omega) g with f|⟨f,_⟩
    · exact (v.alarm f).elim
    · omega
  exact g

theorem priority (u : Chain m C) (v : Threat m K l C)
    (h : k≤2*m+1) (lt : rank (2*m+1) k l<rank (2*m+1) K l)
    (a : High m k l (C m).pos (C m).rem) (d : 1≤D m k l) : False := by
  have lo := v.lower
  have hi := v.upper
  have sz : D m k l<m := by unfold D at hi ⊢;omega
  rcases door u (by omega) l with z|gf
  · obtain ⟨U,J,fs,p,s,y⟩ := prior u v z
    have z' := s.inner
    rw [show (1:Int)+1-1=1 by omega] at z'
    have w := y.mono (site m l 0)
    have t := z_center u l
    have ma := mass_one p v.bound s
    have zero : debt m l J 0=0 := by unfold debt at *;omega
    have v1 := y.ray_fixed (x:=1) (l:=l) (by unfold debt at *;omega)
      (by rw [show (1:Int)-1=0 by omega];unfold debt at *;omega) k
    have n := no_drop p v.bound s (k:=k) (by omega)
    have b := bounds (u.cut (r:=m) (by omega) (by omega)).schedule h t
    unfold High at a
    have d2 : 1+1≤D m k l := by
      by_cases w1 : D m k l<1+1
      · have g := PaidTilt.empty p l h w1; omega
      omega
    have p2 : Surplus m k l U J (1+1) :=
      ⟨by omega,d2,by simpa using z',s.outer,by omega⟩
    obtain ⟨c,q,r⟩ := PaidBirthplace.core p (by omega) (by unfold debt at zero;rw [center_site] at zero;omega)
    obtain ⟨o,i⟩ := ascend q r h sz zero p2
    have j := complete_origin u q (r.trans y) v.bound v.upper z v.alarm
    have e := unique_ground q h v.bound o v.odd i j
    subst k;omega
  exact pending u v (Classical.choice gf) h lt a

#print axioms ascend
#print axioms pending
#print axioms priority
end PaidPriority
