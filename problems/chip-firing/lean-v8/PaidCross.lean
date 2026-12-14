import PaidPriority
namespace PaidCross
open PaidPriority PaidShield PaidDivider PaidHub PaidPole PaidTwins PaidInterior PaidGlide PaidField PaidOpening PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}
variable {x₀ x₁ i₀ : Nat}

theorem mixed (u : Chain m C) (v : Threat m K l C) (p : Even m k (!l) C)
    (lt : rank (2*m+1) k l<rank (2*m+1) K l) : False := by
  have lo := v.lower
  have hi := v.upper
  have o := v.odd
  have e := p.parity
  obtain ⟨w,j⟩ := opposite m k l
  have b := (opposite m K l).2
  have wet := exclude u v p (by omega)
  have a := shift u p.size p.parity (by omega) (transmission u p wet)
  rw [Bool.not_not] at a
  by_cases d : 1≤D m k l
  · exact priority u v p.size lt a d
  rcases door u (by omega) l with z|gf
  · have h := D_bounds m k l p.size
    have one : rank (2*m+1) k l=1 := by omega
    obtain ⟨c,q,r⟩ := origin u (by omega)
    have s := complete_origin u q r v.bound v.upper z v.alarm
    have x := no_drop q.schedule v.bound (x:=0) s (k:=k) (by omega)
    have y := PaidTilt.empty q.schedule l p.size (show D m k l<0+1 by omega)
    have n := of_chain u (t:=(m:Int)-1) (r:=m) (by omega) (by omega) (by omega)
    have g := one_way (r.trans n) one 0
    have t := p.lock.resolve_right (by omega)
    have i := t.count
    have q1 := (u.cut (r:=(m:Int)-1) (by omega) (by omega)).schedule
    obtain ⟨m1,m2⟩ := z_end u (by omega) (!l)
    have m3 := full_end q1 (!l) (by omega) m1 m2
    have m4 := dual (C ((m:Int)-1)).pos l p.size 0
    rw [show (1:Int)-0=1 by omega] at m4
    omega
  exact PaidPriority.pending u v (Classical.choice gf) p.size lt a

theorem inside_bound (q : Schedule m S Q es) (h : k≤2*m+1)
    (j : 1≤D m k l) (a : debt m l Q 0=0) (g : High m k l S Q) :
    ray m k l S 0≤D m k l+1 := by
  have c := contact q h j a g
  have v := bounded q l h (0-1)
  have w : cap (rank (2*m+1) k l) (0-1)≤roof (D m k l) (0-1) :=
    (diamond (rank_ok _ _ l h).1 _).1
  have r := roof_up (D m k l) 0
  have s := PaidEnvelope.slope m k l S 0
  omega

theorem center_compare (S : Conf) (lt : rank (2*m+1) k l≤rank (2*m+1) K l) :
    ray m k l S 0-ray m k l S 1 ≤ ray m K l S 0-ray m K l S 1 := by
  have p := convex_rest lt S 0
  unfold curl between at p
  have a := PaidEnvelope.slope m k l S 0
  have b := PaidEnvelope.slope m K l S 0
  have c := PaidEnvelope.slope m k l S 1
  have d := PaidEnvelope.slope m K l S 1
  rw [show (1:Int)-1=0 by omega] at c d
  rw [show (0:Int)+1=1 by omega] at p
  omega

theorem odd (u : Chain m C) (v : Threat m K l C) (p : Threat m k (!l) C)
    (lt : rank (2*m+1) k l<rank (2*m+1) K l) : False := by
  have a := (opposite m k l)
  have b := (opposite m K l)
  have c := v.upper
  have d := p.upper
  have g := v.lower
  have y := v.odd
  have z := p.odd
  rcases option u v with w|w
  · rcases option u p with h|h
    · have r := (u.cut (r:=m) (by omega) (by omega)).schedule
      have s := z_center u l
      have i := inside_bound r v.bound (by omega) s w.1
      have x := (reflection u p.bound p.odd (by omega) h).2
      rw [Bool.not_not] at x
      have j := PaidShield.convert u p.bound (!l) (by omega)
      rw [Bool.not_not] at j
      have n := inside_bound r p.bound (by have := p.lower;omega) (z_center u (!l)) h.1
      have e := center_compare (C m).pos (show rank (2*m+1) k l≤rank (2*m+1) K l by omega)
      have t := w.1
      unfold High at t
      omega
    rw [Bool.not_not] at h
    exact priority u v p.bound lt h (by omega)
  exact priority u p v.bound (by omega) w (by omega)

#print axioms mixed
#print axioms odd
end PaidCross
