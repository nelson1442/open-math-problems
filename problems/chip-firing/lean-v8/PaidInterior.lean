import PaidGlide
namespace PaidInterior
open PaidGlide PaidField PaidOpening PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}
variable {x₀ x₁ i₀ : Nat}

theorem advance (f : Game m k K l d b h S)
    (u : Legal (2*m+1) (site m l y) S T x₀ x₁)
    (p : Field m k K l d b h) (s : Schedule m T Q es) : Game m k K l d b h T := by
  by_cases c : Low l k (outer l x₀ x₁)
  · exact isolate u p c f s
  by_cases i : Low l k (inner l x₀ x₁)
  · by_cases o : Low l K (outer l x₀ x₁)
    · exact PaidGlide.Game.shift f u p i c o
    · exact PaidGlide.Game.split f u p i o
  by_cases o : Low l K (outer l x₀ x₁)
  · exact PaidGlide.Game.middle f u p i o
  by_cases v : Low l K (inner l x₀ x₁)
  · have r := PaidGlide.Game.shift f.swap (reverse u) p.swap
      ((PaidField.inside _ _ _ _).mpr o) (by rw [outside];exact fun w => w v)
      ((outside _ _ _ _).mpr i)
    simpa using PaidField.Game.swap r
  simpa using PaidField.Game.swap
    (isolate (reverse u) p.swap ((outside _ _ _ _).mpr v) f.swap s)

theorem play (p : Field m k K l d b h) (s : Schedule m S Q es) : Game m k K l d b h S := by
  induction s with
  | start => exact open_game p
  | next e v leg a g ih =>
    apply advance (y:=along m l e.site) (x₀:=e.low) (x₁:=e.high) ih _ p (.next e v leg a g)
    rw [site_inv];exact leg

theorem conflict (p : Field m k K l d b h) (s : Schedule m S Q es)
    (x : 0<P m K l S (d-1)) (z : 0<P m k (!l) S (b-1)) : False := by
  have w := p.pos
  have a := head s l p.low (t:=d-1) (by unfold D;rw [p.rk];omega)
  have g := head s (!l) p.high (t:=b-1) (by unfold D;rw [p.rJ];omega)
  have v : Play d b h (P m k l S) (P m K (!l) S) (between m k K l S) (between m K k (!l) S) :=
    play p s
  apply v.deny
  · unfold between;rw [a];omega
  · unfold between;rw [g];omega

theorem overlap (s : Schedule m S Q es)
    (v : k≤2*m+1) (w : K≤2*m+1)
    (r : rank (2*m+1) K l=2*d) (t : rank (2*m+1) k (!l)=2*b)
    (i : d<m) (j : b<m) (u : m<d+b)
    (a : 0<P m K l S (d-1)) (g : 0<P m k (!l) S (b-1)) : False := by
  have c := (opposite m k l).1
  have n := (opposite m K l).1
  have p : Field m k K l d b (d+b-m) :=
    ⟨by omega,by omega,by omega,v,w,by omega,r,t,by omega⟩
  exact conflict p s a g

#print axioms advance
#print axioms play
#print axioms overlap
end PaidInterior
