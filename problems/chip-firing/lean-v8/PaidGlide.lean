import PaidField
namespace PaidGlide
open PaidField PaidOpening PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}
variable {x₀ x₁ i₀ : Nat}

theorem Game.split (f : Game m k K l d b h S)
    (u : Legal (2*m+1) (site m l y) S T x₀ x₁)
    (p : Field m k K l d b h) (i : Low l k (inner l x₀ x₁)) (o : ¬Low l K (outer l x₀ x₁)) :
    Game m k K l d b h T := by
  have a := nest p.le i
  have r : ¬Low l k (outer l x₀ x₁) := fun v => o (nest p.le v)
  have x := (back u i r).2
  have z := (back u a o).2
  have y₁ := (back (reverse u) ((inside _ _ _ _).mpr r)
    (by rw [outside];exact fun v => v i)).2
  have y₂ := (back (reverse u) ((inside _ _ _ _).mpr o)
    (by rw [outside];exact fun v => v a)).2
  have e : between m k K l T=between m k K l S := by
    funext t;unfold between;rw [x,z];unfold lower;omega
  have n : between m K k (!l) T=between m K k (!l) S := by
    funext t;unfold between;rw [y₁,y₂];unfold lower;omega
  unfold Game at f ⊢;rw [e,n]
  apply f.split _ _ (nonneg _ _ _ _) (convex_prefix _ _ _ _) (nonneg _ _ _ _) (convex_prefix _ _ _ _)
  · intro t;rw [x];unfold lower;split <;> omega
  · intro t;rw [y₂];unfold lower;split <;> omega

theorem Game.middle (f : Game m k K l d b h S)
    (u : Legal (2*m+1) (site m l y) S T x₀ x₁)
    (p : Field m k K l d b h) (i : ¬Low l k (inner l x₀ x₁)) (o : Low l K (outer l x₀ x₁)) :
    Game m k K l d b h T := by
  have z := PaidField.none u i
  have r := PaidField.none (k:=K) (reverse u) (by rw [PaidField.inside];exact fun v => v o)
  have w : 2≤curl (between m k K l S) y := by
    rw [curl_between p.le]
    exact crowd_pair (p:=fun x => Low l K x ∧ ¬Low l k x) u l
      ⟨inner_low u o,i⟩ ⟨o,fun v => i (inner_low u v)⟩
  unfold Game at f ⊢;rw [z,r]
  apply f.middle w
  · intro t;unfold between;rw [z,(strike u o).2];omega
  · intro t;unfold between;rw [r,(strike (reverse u) ((outside _ _ _ _).mpr i)).2];omega

theorem Game.shift (f : Game m k K l d b h S)
    (u : Legal (2*m+1) (site m l y) S T x₀ x₁)
    (p : Field m k K l d b h) (i : Low l k (inner l x₀ x₁))
    (z : ¬Low l k (outer l x₀ x₁)) (o : Low l K (outer l x₀ x₁)) :
    Game m k K l d b h T := by
  have a := back u i z
  have c := PaidField.none (k:=K) (reverse u) (by rw [PaidField.inside];exact fun v => v o)
  have b₁ := (inside _ _ _ _).mpr z
  have b₂ := (back (reverse u) b₁ (by rw [outside];exact fun v => v i)).2
  have w : 1≤curl (between m K k (!l) S) (-y) := by
    rw [curl_between p.swap.le]
    exact crowd_one (p:=fun x => Low (!l) k x ∧ ¬Low (!l) K x)
      (in_bound (reverse u) (!l)) ⟨b₁,by rw [PaidField.inside];exact fun v => v o⟩ (picked (reverse u) (!l)).1
  have e : between m k K l T=lift (between m k K l S) y := by
    funext t;unfold lift between;rw [a.2,(strike u o).2];unfold lower
    split <;> split <;> split <;> omega
  have n : between m K k (!l) T=lower (between m K k (!l) S) (-y) := by
    funext t;unfold between;rw [c,b₂];unfold lower;dsimp;omega
  unfold Game at f ⊢;rw [e,n,a.2,c]
  apply f.shift a.1 w _ _ (nonnegative p.swap.le _) (convex_rest p.swap.le _)
  · rw [←a.2];exact nonneg _ _ _ _
  · rw [←a.2];exact convex_prefix _ _ _ _

#print axioms Game.split
#print axioms Game.middle
#print axioms Game.shift
end PaidGlide
