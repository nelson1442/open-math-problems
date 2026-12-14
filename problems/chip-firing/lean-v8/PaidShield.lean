import PaidDivider
namespace PaidShield
open PaidDivider PaidHub PaidPole PaidTwins PaidInterior PaidGlide PaidField PaidOpening PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}
variable {x₀ x₁ i₀ : Nat}

theorem contact (q : Schedule m S Q es) (h : k≤2*m+1)
    (j : 1≤D m k l) (a : debt m l Q 0=0) (g : High m k l S Q) :
    P m k l S 0=roof (D m k l) 0 := by
  have w := outward_debt q.valid l (by omega) (by omega : (0:Int)≤1) (by omega)
  have t := capacity q l h (by omega) j (by rw [show (1:Int)-1=0 by omega];omega) w
  rw [show (1:Int)-1=0 by omega] at t
  have v : H m k l S Q 0=0 := by unfold High at g;omega
  unfold H at v;unfold roof;omega

theorem strong (q : Schedule m S Q es) (h : k≤2*m+1) (r : K≤2*m+1)
    (ea : rank (2*m+1) k l=2*D m k l) (ev : rank (2*m+1) K l=2*D m K l)
    (lt : D m k l<D m K l) (j : 1≤D m k l)
    (a : debt m l Q 0=0) (g : High m k l S Q) : Dry m K l S 0 := by
  apply Classical.byContradiction;intro bad
  obtain ⟨T,R,_,w,p,s⟩ := witness q r bad
  have v := (fixed w (Int.le_refl _) k).2
  have i := PaidDivider.advance w k
  have n := contact p h j (by omega) (by unfold High at g ⊢;omega)
  have x := up (D m k l) 0
  have t := erasure p h r ea ev lt (show 0<D m k l by omega) (by omega)
  omega

theorem convert (u : Chain m C) (h : k≤2*m+1) (l : Bool) (hm : 0<m) :
    ray m k l (C m).pos 0 = rank (2*m+1) k l -
      (m-1+debt m (!l) (C m).rem 1)+ray m k (!l) (C m).pos 1 := by
  rw [dual _ l h,show (1:Int)-0=1 by omega,
    full_one hm (u.cut (by omega) (by omega)).schedule (z_center u (!l))]

theorem shift (u : Chain m C) (h : k≤2*m+1) (e : rank (2*m+1) k l=2*D m k l)
    (hm : 0<m) (w : D m k l+1≤ray m k l (C m).pos 0) :
    High m k (!l) (C m).pos (C m).rem := by
  have v := convert u h l hm
  have d := (opposite m k l).2
  unfold High;omega

theorem convert_odd (u : Chain m C) (h : k≤2*m+1)
    (e : rank (2*m+1) k l=2*D m k l+1) (hm : 0<m) (w : D m k l+2≤ray m k l (C m).pos 0) :
    High m k (!l) (C m).pos (C m).rem := by
  have v := convert u h l hm
  have d := (opposite m k l).2
  unfold High;omega

theorem option (u : Chain m C) (p : Threat m k l C) :
    Tall m k l (C m).pos (C m).rem ∨ High m k (!l) (C m).pos (C m).rem := by
  have lo := p.lower
  have hi := p.upper
  obtain ⟨c,q,r⟩ := origin u (by omega)
  rcases door u (by omega) l with b|gf
  · exact Or.inl (source_high u r (complete_origin u q r p.bound p.upper b p.alarm))
  let g := Classical.choice gf
  rcases p.pending_source g q r with z|z
  · exact Or.inl (source_high u r z)
  right
  have e := (strike g.central z.seed.1).1
  have y := z.seed.2
  have s := PaidEnvelope.slope m k l (C m).pos 1
  rw [show (1:Int)-1=0 by omega] at s
  have t := PaidEnvelope.slope m k l (C m).pos 0
  unfold curl at e;rw [show (0:Int)+1=1 by omega] at e
  exact convert_odd u p.bound p.odd (by omega) (by omega)

theorem reflection (u : Chain m C) (h : k≤2*m+1)
    (o : rank (2*m+1) k l=2*D m k l+1) (hm : 0<m)
    (z : Tall m k l (C m).pos (C m).rem) :
    D m k (!l)-1+debt m (!l) (C m).rem 1≤ray m k (!l) (C m).pos 1 ∧
    D m k (!l)+1≤ray m k (!l) (C m).pos 0 := by
  have a := convert u h l hm
  have b := convert u h (!l) hm
  rw [Bool.not_not] at b
  obtain ⟨v,w⟩ := opposite m k l
  unfold Tall High at z;omega

theorem exclude (u : Chain m C) (p : Threat m k l C) (v : Even m K (!l) C)
    (lt : D m k (!l)<D m K (!l)) : Dry m K (!l) (C m).pos 0 := by
  have lo := p.lower
  have hi := p.upper
  have o := p.odd
  obtain ⟨a,b⟩ := opposite m k l
  have t := (u.cut (r:=m) (by omega) (by omega)).schedule
  rcases option u p with s|s
  · obtain ⟨x,y⟩ := reflection u p.bound p.odd (by omega) s
    exact shield t p.bound v.size (by omega) v.parity lt (by omega) (z_center u (!l)) x y
  · exact strong t p.bound v.size (by omega) v.parity lt (by omega) (z_center u (!l)) s

#print axioms option
#print axioms exclude
end PaidShield
