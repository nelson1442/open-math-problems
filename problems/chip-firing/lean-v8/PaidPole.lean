import PaidTwins
namespace PaidPole
open PaidTwins PaidInterior PaidGlide PaidField PaidOpening PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}
variable {x₀ x₁ i₀ : Nat}

theorem pole (q : Schedule m S Q es) (h : k≤2*m+1) (z : rank (2*m+1) k l=1)
    (a : 1≤ray m k l S 0) (w : K≤2*m+1)
    (r : rank (2*m+1) K l=2*D m K l) (j : 1≤D m K l) :
    Dry m K l S 0 := by
  apply Classical.byContradiction;intro bad
  obtain ⟨T,R,fs,p,v,d⟩ := witness q w bad
  have t := (fixed p (Int.le_refl _) k).1
  have sl := PaidEnvelope.slope m k l T 0
  have nn := nonneg m k l T 0
  obtain ⟨u,f,s⟩ := establish v (PaidCharge.scheme 0 (D m K l-1) (by omega))
    (k:=k) (K:=K) (l:=l) (by omega)
    (PaidCharge.start h w (by omega) (by omega) (by omega))
  have top : u≤0 := by
    by_cases y : 0<u
    · have b := s.ready.strict (0-1) (by omega)
      have c := s.ready.major (0-1)
      have r' : roof 0 (0-1)=1 := by decide
      omega
    omega
  have e := s.holds top (D m K l-1)
  unfold PaidDyad.between PaidCharge.charge at e
  rw [PaidRoof.zero (by omega),PaidRoof.zero (by omega)] at e
  have g := s.ready.major (D m K l-1)
  have b : 0≤roof (u-1) (D m K l-1) := (tri_bound _).1
  omega

theorem full_end (q : Schedule m S Q es) (l : Bool)
    (hm : 0<m) (a : debt m l Q 0= -1) (b : debt m l Q 1=0) :
    full m l S 1=m := by
  rw [full_count q _ (by omega) (by omega),show (1:Int)-1=0 by omega]
  unfold debt at *;omega

theorem last (u : Chain m C) (p : Even m K l C) (v : Even m k (!l) C)
    (i : D m K l=m) : False := by
  have z := p.lock.resolve_right (by omega)
  have g := p.pos
  have q := (u.cut (r:=(m:Int)-1) (by omega) (by omega)).schedule
  obtain ⟨a,b⟩ := z_end u (by omega) l
  have f := full_end q l (by omega) a b
  have n := z.count
  have d := dual (C ((m:Int)-1)).pos (!l) p.size 0
  rw [Bool.not_not,show (1:Int)-0=1 by omega] at d
  have w := (opposite m K l).1
  have y := p.parity
  exact v.wet u (pole q p.size (by omega) (by omega) v.size v.parity v.pos)

theorem clash (u : Chain m C) (p : Even m K l C) (v : Even m k (!l) C)
    (t : m<D m K l+D m k (!l)) : False := by
  have z := D_bounds m K l p.size
  have w := D_bounds m k (!l) v.size
  by_cases x : D m K l=m
  · exact last u p v x
  by_cases y : D m k (!l)=m
  · exact last u v (by simpa using p) y
  exact PaidTwins.inner u p v (by omega) (by omega) t

#print axioms pole
#print axioms clash
end PaidPole
