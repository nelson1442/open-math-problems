import PaidPole
namespace PaidHub
open PaidPole PaidTwins PaidInterior PaidGlide PaidField PaidOpening PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}
variable {x₀ x₁ i₀ : Nat}

def High (m k : Nat) (l : Bool) (S : Conf) (Q : Clock) : Prop :=
  D m k l+debt m l Q 1 ≤ ray m k l S 1

def Tall (m k : Nat) (l : Bool) (S : Conf) (Q : Clock) : Prop :=
  High m k l S Q ∧ D m k l+1 ≤ ray m k l S 0

theorem grow (w : Run m S Q T R) (k : Nat) (l : Bool) (x : Int) :
    ray m k l S x-debt m l Q x ≤ ray m k l T x-debt m l R x := by
  induction w with
  | nil => exact Int.le_refl _
  | @cons S Q es X T R e _ u _ _ _ ih =>
    apply Int.le_trans _ ih
    let y := along m l e.site
    have z : e.site=site m l y := (site_inv _ _ _).symm
    have v : Legal (2*m+1) (site m l y) S X e.low e.high := by rw [←z];exact u
    rw [z,drop_debt,flux v];unfold bit;omega

theorem one_way (w : Run m S Q T R) (h : rank (2*m+1) k l=1) (x : Int) :
    ray m k l T x≤ray m k l S x := by
  induction w with
  | nil => exact Int.le_refl _
  | @cons S Q es X T R e _ u _ _ _ ih =>
    apply Int.le_trans ih
    have z : ¬Low l k (PaidFlux.outer l e.low e.high) := by
      have a := u.lt;have b := u.bound
      cases l <;>simp [rank,Low,PaidFlux.outer] at h ⊢ <;> omega
    have v : Legal (2*m+1) (site m l (along m l e.site)) S X e.low e.high := by
      rw [site_inv];exact u
    rw [flux v];unfold bit;simp only [z,and_false,if_false];omega

theorem full_one (hm : 0<m) (q : Schedule m S Q es) (z : debt m l Q 0=0) :
    full m l S 1=m-1+debt m l Q 1 := by
  rw [full_count q _ (by omega) (by omega : (1:Int)≤m),show (1:Int)-1=0 by omega]
  unfold debt at *; omega

theorem bounds (q : Schedule m S Q es) (h : k≤2*m+1)
    (z : debt m l Q 0=0) : ray m k l S 1≤D m k l+debt m l Q 1 := by
  have w := outward_debt q.valid l (by omega) (by omega : (0:Int)≤1) (by omega)
  by_cases y : 1≤D m k l
  · have a := capacity q l h (by omega) y (by rw [show (1:Int)-1=0 by omega];omega) w
    rw [show (1:Int)-1=0 by omega] at a;omega
  rw [PaidTilt.empty q l h (by omega)]
  have r := D_bounds m k l h;omega

theorem source_high (u : Chain m C) (r : Run m S Q (C m).pos (C m).rem)
    (s : Surplus m k l S Q 1) : Tall m k l (C m).pos (C m).rem := by
  have a := s.pop;have b := s.outer;have c := s.inner
  rw [show (1:Int)-1=0 by omega] at c
  have x := grow r k l 1
  have y := grow r k l 0
  have t := z_center u l
  have z := ray_desc m k l S 0
  rw [show (0:Int)+1=1 by omega] at z
  exact ⟨by unfold High;omega,by omega⟩

theorem transmission (u : Chain m C) (p : Even m k l C)
    (a : Dry m k l (C m).pos 0) : D m k l+1≤ray m k l (C m).pos 0 := by
  have h := p.pos
  have b := D_bounds m k l p.size
  obtain ⟨A,w⟩ := u.step m (by omega) (by omega)
  have hm : width m m=m := by unfold width;omega
  obtain ⟨d,v⟩ := (geometry w.enter w.exit w.wave w.batch (by omega)).1 m (by omega)
  obtain ⟨i,j,p1,eq⟩ := central w.wave.band d v
  have leg : Legal (2*m+1) (site m l 0) (C m).pos A.pos i j := by
    rw [center_site];exact p1
  have bad : ¬Dry m k l A.pos 0 := by
    intro f
    have g := (z_end u (by omega) l).1
    have e := z_center u l
    apply p.wet u
    apply (of_slice w.batch).dry _ f
    rw [eq];unfold debt at e g;rw [center_site] at e g ⊢;unfold drop;omega
  apply Classical.byContradiction;intro lo
  apply bad;apply a.keep leg
  intro _ va vb
  have ou : Low l k (PaidFlux.outer l i j) := by cases l <;>simp [PaidFlux.outer,va,vb]
  have sg := (strike leg ou).1
  have t := PaidEnvelope.slope m k l (C m).pos 0
  have e := a 1 (by omega)
  have x := roof_up (D m k l-1) 1
  rw [show (1:Int)-1=0 by omega] at x
  unfold curl at sg;rw [show (0:Int)+1=1 by omega] at sg;omega

#print axioms grow
#print axioms transmission
end PaidHub
