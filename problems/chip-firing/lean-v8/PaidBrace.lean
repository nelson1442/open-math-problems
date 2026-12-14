import PaidCloak
namespace PaidBrace
open PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}

def Inside (A F : Pot) (d : Int) : Prop := ∀ t, A t+F t≤roof d t

theorem lift_fits (a : Inside A F d) (cv : Convex A) (y1 : 1≤curl A y)
    (g : Gain F y z) : Inside (lower A y) (lift F z) d := by
  have yz := g.high
  have st : A y+F y<roof d y := by
    have r := g.filled y (by omega) yz
    have t := bend d y;have h := a (y-1);have e := a (y+1)
    unfold curl at r t y1;omega
  intro t
  by_cases h : y≤t ∧ t≤z
  · have c : A t+F t<roof d t := by
      apply step_left (P:=fun i => A i+F i<roof d i) h.1 st
      intro i _ hi ih
      have r := g.filled (i+1) (by omega) (by omega)
      have b := bend d (i+1);have p := a (i+1+1);have t := cv (i+1)
      unfold curl at t b r;rw [show i+1-1=i by omega] at t b r;omega
    unfold lower lift;omega
  have := a t;unfold lower lift;omega

theorem lift_ribbon (p : Wing d h A F)
    (i : Inside (lower A y) (lift F z) d) (n : ∀ t, 0≤lower A y t)
    (v : Match h (lift F z) G') (e : Ribbon b h G') :
    Ribbon d h (lift F z) := by
  refine ⟨p.rib.high,p.rib.low,?_,?_,?_⟩
  · intro t a
    have x := i t;have j := n t
    rw [PaidRoof.zero a] at x
    unfold lift at x ⊢
    rw [p.rib.flat t a] at x ⊢;omega
  · intro t;have := v t;have := e.small (1-t);omega
  · intro t;rw [reflected v];exact e.stable _

theorem short (w : Within d A W) (p : Strand d W) (v : Strand d V)
    (yz : z<y) (j : ∀ i, V i≤W i+(if i=z+1 then 1 else 0)) :
    Within d (lower A y) V := by
  intro t
  have a : area d V t≤area d W t+(if t≤z then 1 else 0) := by
    by_cases hi : d≤t
    · rw [rim_empty hi,rim_empty hi];omega
    apply step_right (P:=fun i => area d V i≤area d W i+(if i≤z then 1 else 0)) (y:=d)
      (by omega) (by rw [rim_empty (by omega),rim_empty (by omega)];omega)
    intro i a b ih
    have s := j i;have n := p.diff i;have m := v.diff i
    unfold q at n m;omega
  have := w t;unfold lower;omega

theorem retreat (p : Wing d h A F)
    (rr : Ribbon d h (lift F z)) (yz : z<y) (a : 1≤curl A y)
    (w : Mirror d b h A B F G) : Mirror d b h (lower A y) B (lift F z) (lower G (-z)) := by
  have gx : ∀ t, crest d h (lift F z) t≤crest d h F t+(if t=z+1 then 1 else 0) := by
    intro t;unfold crest;rw [lifted];omega
  have lx : ∀ t, lock h (lift F z) t≤lock h F t+(if t=z+1 then 1 else 0) := by
    intro t;unfold lock;rw [lifted];omega
  have ge : ∀ t, crest b h (lower G (-z)) t≤crest b h G t := by
    intro t;unfold crest;rw [lowered];omega
  have le : ∀ t, lock h (lower G (-z)) t≤lock h G t := by
    intro t;unfold lock;rw [lowered];omega
  have hi := p.high a;have lh := p.rib.low
  refine ⟨short w.1 p.rib.crest rr.crest yz gx,Within.down w.2.1 (fun _ => Int.le_refl _) ge,?_,?_⟩
  · intro hit;rw [lowered] at hit
    exact short (w.2.2.1 (by omega)) p.rib.lock rr.lock yz lx
  · intro hit;rw [lifted] at hit
    exact Within.down (w.2.2.2 (by omega)) (fun _ => Int.le_refl _) le

theorem assemble (p : Wing d h A F) (r : Wing b h B G) (i : Inside A F d)
    (v : Match h F G) (w : Mirror d b h A B F G) (g : Gain F (min y z) z)
    (a : 1≤curl A y) (nn : ∀ t, 0≤lower A y t) (cv : Convex (lower A y))
    (n : Match h (lift F z) (lower G (-z))) (s : Ribbon b h (lower G (-z))) :
    Inside (lower A y) (lift F z) d ∧ Ribbon d h (lift F z) ∧
    Mirror d b h (lower A y) B (lift F z) (lower G (-z)) := by
  by_cases yz : z<y
  · have good : Inside (lower A y) (lift F z) d := by
      intro t;have := i t;unfold lower lift;omega
    have rr := lift_ribbon p good nn n s
    exact ⟨good,rr,retreat p rr yz a w⟩
  rw [show min y z=y by omega] at g
  have good := lift_fits i p.cv a g
  have rr := lift_ribbon p good nn n s
  refine ⟨good,rr,?_⟩
  have r1 : Wing d h (lower A y) (lift F z) := ⟨p.room,rr,cv,nn,by
    intro t;have := p.bounded t;unfold lower;omega⟩
  have r2 : Wing b h B (lower G (-z)) := ⟨r.room,s,r.cv,r.nonneg,r.bounded⟩
  have a1 : Step A F (lower A y) (lift F z) := .mixed g a
  have b1 : Step B G B (lower G (-z)) := .quiet (fun _ => Int.le_refl _)
    (by intro t;rw [lowered];omega)
  exact w.next p r r1 r2 a1 b1 (Or.inr (by rw [lowered];omega)) v n

#print axioms lift_fits
#print axioms assemble
end PaidBrace
