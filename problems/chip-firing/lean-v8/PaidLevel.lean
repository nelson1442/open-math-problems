import PaidRibbon
namespace PaidLevel
open PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}

def Within (d : Int) (A W : Pot) : Prop := ∀ t, A t+area d W t≤roof (d-1) t

def Cold (d h : Int) (A F : Pot) : Prop := Within d A (crest d h F)
def Held (d h : Int) (A F : Pot) : Prop := Within d A (lock h F)

/-- A single rightward shift of a stable middle near y into the next vacancy. -/
structure Gain (F : Pot) (y z : Int) : Prop where
  high : y≤z
  filled : ∀ t, y≤t → t≤z → curl F t=1
  hole : curl F (z+1)=0

theorem Gain.total (p : Gain F y z) (a : y≤t) (b : t≤z+1) :
    q F t=q F (z+1)+(z+1-t) := by
  apply step_right (P:=fun i => q F i=q F (z+1)+(z+1-i)) b (by omega)
  intro i lo hi ih
  have z1 := p.filled (i-1) (by omega) (by omega)
  have vv := slopes F (i-1)
  rw [show i-1+1=i by omega] at vv;omega

theorem Gain.top (p : Gain F y z) (s : Ribbon d h (lift F z)) (u : Ribbon d h F) :
    z<d := by
  by_cases g : d≤z
  · have v := s.flat z g
    unfold lift at v;rw [u.flat z g,if_pos (by omega)] at v;omega
  have := p.high;omega

theorem Within.down (u : Within d A W) (a : ∀ t, B t≤A t)
    (w : ∀ t, V t≤W t) : Within d B V := by
  intro t;have := u t;have := area_mono w d t;have := a t;omega

theorem Within.self (u : Within d A W) (p : Strand d W)
    (a : 2≤curl A y) (b : ∀ t, B t=A t+if y=t then 1 else 0) : Within d B W := by
  intro t;rw [b]
  have v := u t
  by_cases e : y=t
  · subst t
    have v1 := u (y-1);have v2 := u (y+1);have q1 := p.convex y;have q2 := bend (d-1) y
    unfold curl at *;omega
  omega

theorem full_run (u : Strand d W) (n : Within d A W) (v : Convex A)
    (s : t≤y) (g : ∀ i, t≤i → i<y → W i-W (i+1)=1)
    (end1 : A y+area d W y<roof (d-1) y) : A t+area d W t<roof (d-1) t := by
  apply step_right (P:=fun i => A i+area d W i<roof (d-1) i) s end1
  intro i a b ih
  have cv := v (i-1)
  have old := n (i-1-1)
  have lim := bend (d-1) (i-1)
  have z := g (i-1) (by omega) (by omega)
  rw [←u.diff,←u.diff,slopes] at z
  unfold curl at cv lim z
  rw [show i-1+1=i by omega] at cv lim z
  omega

theorem positive_guard (p : Ribbon d h F) (u : ∀ t, A t≤roof (d-h) t) (a : 0≤t) :
    A t+area d (crest d h F) t≤roof (d-1) t := by
  have w := p.high;have z := p.low
  have v : roof (d-h) t+area d (crest d h F) t≤roof (d-1) t := by
    by_cases big : d≤t
    · rw [PaidRoof.zero (d:=d-h) (by omega),rim_empty (by omega),PaidRoof.zero (d:=d-1) (by omega)];omega
    apply step_right (P:=fun i => roof (d-h) i+area d (crest d h F) i≤roof (d-1) i)
      (y:=d) (by omega)
      (by rw [PaidRoof.zero (d:=d-h) (by omega),rim_empty (by omega),PaidRoof.zero (d:=d-1) (by omega)]; omega)
    intro i a b ih
    have r := p.crest.diff i
    rw [roof_up,roof_up]
    unfold q at r
    have x : crest d h F i≤min (h-1) (d-i) := by
      unfold crest;rw [if_neg (by omega),show max (d-i) 0=d-i by omega];omega
    omega
  have := u t;omega

theorem cold_shift (u : Ribbon d h F) (p : Ribbon d h (lift F z))
    (a : ∀ t, A t≤roof (d-h) t) (c : Convex A) (w : Cold d h A F)
    (g : Gain F y z) : Cold d h (lower A y) (lift F z) := by
  have lo := u.low
  have hi := g.top p u
  by_cases eq : crest d h (lift F z) (z+1)=crest d h F (z+1)
  · have k : crest d h (lift F z)=crest d h F := by
      funext t;by_cases e : t=z+1
      · rwa [e]
      unfold crest;rw [lifted,if_neg e,Int.add_zero]
    unfold Cold;rw [k];exact w.down (by intro t;unfold lower;omega) (fun t => Int.le_refl _)
  have zz : 0<z+1 := by
    unfold crest at eq
    by_cases t : z+1≤0
    · rw [if_pos t,if_pos t] at eq;contradiction
    omega
  have e : crest d h (lift F z) (z+1)=crest d h F (z+1)+1 ∧
      h-1-z≤q F (z+1) := by
    unfold crest at eq ⊢
    rw [if_neg (by omega),if_neg (by omega),lifted,if_pos rfl] at eq ⊢
    omega
  have run := g.total (Int.le_refl _) (by have := g.high;omega)
  have yl : 1-h≤y := by have := (u.small y).2;omega
  have mv := area_step u.crest p.crest hi (by
    intro t;by_cases v : t=z+1
    · rw [if_pos v,v];exact e.1
    rw [if_neg v];unfold crest;rw [lifted,if_neg v];simp)
  intro t
  rw [mv]
  by_cases tn : t<0
  · by_cases ty : t<y
    · have := w t;unfold lower lift;omega
    have end1 := positive_guard p a (t:=0) (by omega)
    rw [mv] at end1
    unfold lift at end1
    have v := full_run u.crest w c (show t≤0 by omega) (by
      intro i a b;unfold crest;rw [if_pos (by omega),if_pos (by omega)];omega) (by omega)
    unfold lower lift;omega
  · have v := positive_guard p a (t:=t) (by omega)
    rw [mv] at v;unfold lower;omega

#print axioms Within.self
#print axioms full_run
#print axioms cold_shift
end PaidLevel
