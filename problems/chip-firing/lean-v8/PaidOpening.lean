import PaidDuet
namespace PaidOpening
open PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}

def start (d : Int) (t : Int) := d*max (-t) 0

theorem cap_diff (i t : Int) : q (cap i) t =
    if t≤0 then i-max (i/2+t) 0 else max (i/2-t+1) 0 := by
  unfold q
  by_cases g : t≤0
  · rw [if_pos g,negative _ (by omega),negative _ g,Int.mul_sub,Int.mul_one]
    have a := backward (i/2+t)
    rw [show i/2+(t-1)=i/2+t-1 by omega];omega
  rw [if_neg g]
  unfold cap;rw [if_pos (by omega),if_pos (by omega)]
  have a := backward (i/2-(t-1));rw [show i/2-(t-1)-1=i/2-t by omega,
    show i/2-(t-1)=i/2-t+1 by omega] at a
  rw [show i/2-(t-1)=i/2-t+1 by omega];omega

theorem first (a : 1≤h) (b : h<d) : Ribbon d h (cap (2*h-1)) := by
  refine ⟨by omega,a,?_,?_,?_⟩
  · intro t g;unfold cap;rw [if_pos (by omega),tri_base _ (by omega)]
  · intro t;rw [cap_diff];omega
  · intro t;exact ⟨convex_start (by omega) _,at_most_one _ _ (by omega)⟩

theorem clipped (a : 1≤h) (b : h<d) :
    area d (crest d h (cap (2*h-1)))=cap (2*h-2) := by
  apply area_eq (first a b).crest
  · intro t g;unfold cap;rw [if_pos (by omega),tri_base _ (by omega)]
  intro t;unfold crest;rw [cap_diff,cap_diff];omega

theorem complementary : Match h (cap (2*h-1)) (cap (2*h-1)) := by
  intro t;rw [cap_diff,cap_diff];omega

theorem raw_cap (t : Int) :
    start i t≤cap i t := by
  unfold start
  by_cases g : t≤0
  · rw [negative i g,show max (-t) 0= -t by omega,Int.mul_neg]
    have := (tri_bound (i/2+t)).1;omega
  unfold cap;rw [if_pos (by omega),show max (-t) 0=0 by omega,Int.mul_zero]
  exact (tri_bound _).1

theorem stacks (l : 0≤d) (z : i/2≤d) (w : i+y≤2*d+1) :
    Inside (start y) (cap i) d := by
  intro t
  by_cases e : 0≤t
  · unfold start cap;rw [if_pos e,show max (-t) 0=0 by omega,Int.mul_zero,Int.zero_add]
    exact PaidRoof.mono z t
  unfold start
  rw [negative i (by omega),show max (-t) 0= -t by omega,
    show triangle (i/2+t)=roof (i/2) (-t) by unfold roof;rw [Int.sub_neg]]
  have v := PaidRoof.mono z (-t)
  have g := (PaidRoof.mirror d l (x:=-t) (by omega)).1
  rw [Int.neg_neg] at g
  have c := Int.mul_le_mul_of_nonneg_right w (show 0≤ -t by omega)
  rw [Int.add_mul,Int.mul_neg i] at c;omega

theorem wing (a : 1≤h) (b : h<d) :
    Wing d h (start (2*(d-h)+1)) (cap (2*h-1)) := by
  refine ⟨b,first a b,?_,?_,?_⟩
  · intro t
    have v := Int.mul_le_mul_of_nonneg_left
      (show 2*max (-t) 0≤max (-(t-1)) 0+max (-(t+1)) 0 by omega)
      (show 0≤2*(d-h)+1 by omega)
    rw [Int.mul_add,←Int.mul_assoc,Int.mul_comm _ 2,Int.mul_assoc] at v
    unfold curl start;omega
  · intro t;exact Int.mul_nonneg (by omega) (by omega)
  · intro t
    have g := stacks (i:=0) (y:=2*(d-h)+1) (d:=d-h) (by omega) (by omega) (by omega) t
    have f := raw_cap (i:=0) t
    unfold start at f;rw [Int.zero_mul] at f;omega

theorem cold (a : 1≤h) (b : h<d) :
    Cold d h (start (2*(d-h)+1)) (cap (2*h-1)) := by
  intro t;rw [clipped a b]
  exact stacks (by omega) (by omega) (by omega) t

theorem begin_play (a : 1≤h) (l : h<d) (r : h<b) :
    Play d b h (start (2*(d-h)+1)) (start (2*(b-h)+1)) (start (2*h-1)) (start (2*h-1)) := by
  refine ⟨_,_,wing a l,wing a r,stacks (by omega) (by omega) (by omega),
    stacks (by omega) (by omega) (by omega),raw_cap,raw_cap,
    ?_,complementary,cold a l,cold a r,?_,?_⟩
  · intro t;unfold start
    by_cases p : 0≤t
    · rw [negative _ (t:=-t) (by omega),show max (-t) 0=0 by omega,Int.mul_zero,Int.neg_neg,
        show max t 0=t by omega,Int.mul_neg]
      unfold cap;rw [if_pos p,show (2*h-1)/2-t=(2*h-1)/2+ -t by omega];omega
    rw [negative _ (t:=t) (by omega),Int.neg_neg,show max (-t) 0= -t by omega,
      show max t 0=0 by omega,Int.mul_neg,Int.mul_zero]
    unfold cap;rw [if_pos (by omega),Int.sub_neg ((2*h-1)/2) t];omega
  · intro g;rw [cap_diff] at g;omega
  · intro g;rw [cap_diff] at g;omega

#print axioms clipped
#print axioms begin_play
end PaidOpening
