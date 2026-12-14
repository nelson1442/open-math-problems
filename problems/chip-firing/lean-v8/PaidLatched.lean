import PaidLevel
namespace PaidLatched
open PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}

theorem rays (u : Ribbon d h F) (a : x≤t) :
    q F t≤q F x ∧ q F x≤q F t+(t-x) := by
  apply step_left (P:=fun i => q F i≤q F x ∧ q F x≤q F i+(i-x)) a (by omega)
  intro i _ _ ih;have := slopes F i;have := u.stable i;omega

theorem enter (u : Ribbon d h F) (w : Cold d h A F) (gap : q F d=0)
    (at0 : q F 0≤h-1) : Held d h A F := by
  apply Within.down w (fun _ => Int.le_refl _)
  intro t
  by_cases neg : t≤0
  · have z := rays u neg
    have := u.low
    unfold lock crest;rw [if_pos neg];omega
  have a := (rays u (show 0≤t by omega)).1
  have b : q F t≤max (d-t) 0 := by
    by_cases g : d<t
    · rw [u.none g];omega
    have := rays u (show t≤d by omega);omega
  have := u.high
  have := u.low
  unfold lock crest;rw [if_neg neg];omega

def Locked (h : Int) (F : Pot) : Prop := ∀ t, -h≤t → q F t≤2*h-2

theorem excludes (u : Ribbon d h F) (a : 0≤A (d-1))
    (m : Locked h F) (w : Held d h A F) : q F d=0 := by
  have v := w (d-1)
  rw [PaidRoof.zero (by omega)] at v
  have s := u.lock.diff d
  unfold q at s;rw [rim_empty (t:=d) (d:=d) (by omega)] at s
  have := u.low;have := u.high
  have t := m d (by omega)
  have z := (u.small d).1
  have f : lock h F d≤0 := by omega
  unfold lock at f;omega

theorem same_run (u : Ribbon d h F) (p : Locked h F) (g : Gain F y z)
    (sz : h-2-z≤q F (z+1)) :
    ∀ t, y≤t → t≤z → lock h F t-lock h F (t+1)=1 := by
  have a := g.total (Int.le_refl _) (by have := g.high;omega)
  have b := (u.small y).2
  have c : -h≤y := by omega
  intro t l r
  have x := g.total l (by omega)
  have y' := g.total (t:=t+1) (by omega) (by omega)
  have t1 := p t (by omega)
  have t2 := p (t+1) (by omega)
  have s := (u.small (t+1)).1
  unfold lock;omega

theorem held_shift (u : Ribbon d h F) (p : Ribbon d h (lift F z))
    (c : Convex A) (w : Held d h A F) (m : Locked h F)
    (g : Gain F y z) (a : 1≤curl A y) : Held d h (lower A y) (lift F z) := by
  have hi := g.top p u
  by_cases eq : lock h (lift F z) (z+1)=lock h F (z+1)
  · have k : lock h (lift F z)=lock h F := by
      funext t;by_cases e : t=z+1
      · rwa [e]
      unfold lock;rw [lifted,if_neg e,Int.add_zero]
    unfold Held;rw [k];exact w.down (by intro t;unfold lower;omega) (fun t => Int.le_refl _)
  have e : lock h (lift F z) (z+1)=lock h F (z+1)+1 ∧ h-2-z≤q F (z+1) := by
    unfold lock at eq ⊢
    rw [lifted,if_pos rfl] at eq ⊢
    omega
  have run := same_run u m g e.2
  have yz := g.high
  have mv := area_step u.lock p.lock hi (by
    intro t;by_cases v : t=z+1
    · rw [if_pos v,v];exact e.1
    rw [if_neg v];unfold lock;rw [lifted,if_neg v];simp)
  have st : A y+area d (lock h F) y<roof (d-1) y := by
    have o := w (y-1);have e := w (y+1);have t := bend (d-1) y
    have r := run y (by omega) yz;rw [←u.lock.diff,←u.lock.diff,slopes] at r
    unfold curl at r t a;omega
  intro t;rw [mv]
  by_cases a : y≤t ∧ t≤z
  · have s : A t+area d (lock h F) t<roof (d-1) t := by
      apply step_left (P:=fun i => A i+area d (lock h F) i<roof (d-1) i) a.1 st
      intro i x b ih
      have v := w (i+1+1)
      have k := c (i+1)
      have t := bend (d-1) (i+1)
      have r := run (i+1) (by omega) (by omega)
      rw [←u.lock.diff,←u.lock.diff,slopes] at r
      unfold curl at k t r
      rw [show i+1-1=i by omega] at r t k
      omega
    unfold lower lift;omega
  · have := w t;unfold lower lift;omega

#print axioms enter
#print axioms excludes
#print axioms held_shift
end PaidLatched
