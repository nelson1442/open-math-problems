import PaidSide
namespace PaidRibbon
open PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
open PaidTerminal (total allZero)

def q (F : Pot) (t : Int) := F (t-1)-F t

def area (d : Int) (f : Pot) (t : Int) :=
  total (d-t).toNat (fun i => f (d-i))

def lift (F : Pot) (z : Int) (t : Int) := F t + (if t≤z then 1 else 0)

def crest (d h : Int) (F : Pot) (t : Int) :=
  if t≤0 then min (2*h-2) (h-1-t)
  else min (min (h-1) (max (d-t) 0)) (max (q F t) (max (h-t) 0))

def lock (h : Int) (F : Pot) (t : Int) :=
  min (2*h-2) (max (q F t) (max (h-1-t) 0))

theorem slopes (F : Pot) (t : Int) : q F t-q F (t+1)=curl F t := by
  unfold q curl;rw [show t+1-1=t by omega];omega

theorem rim (d t : Int) : q (roof d) t=max (d-t+1) 0 := by
  unfold q;rw [roof_up];omega

theorem lifted (F : Pot) (z t : Int) :
    q (lift F z) t=q F t+if t=z+1 then 1 else 0 := by unfold q lift;omega

theorem lowered (F : Pot) (z t : Int) :
    q (lower F z) t=q F t-if t=z then 1 else 0 := by unfold q lower;omega

theorem rim_empty (u : d≤t) : area d F t=0 := by
  unfold area;rw [show (d-t).toNat=0 by omega];rfl

structure Strand (d : Int) (W : Pot) : Prop where
  bottom : ∀ t, 0≤W t
  down : ∀ t, W (t+1)≤W t
  cutoff : ∀ t, d<t → W t=0

theorem Strand.diff (u : Strand d W) (t : Int) :
    q (area d W) t=W t := by
  unfold q
  by_cases g : d<t
  · rw [rim_empty (by omega),rim_empty (by omega),u.cutoff _ g];omega
  unfold area
  rw [show (d-(t-1)).toNat=(d-t).toNat+1 by omega,total,show d-↑(d-t).toNat=t by omega]
  omega

theorem Strand.convex (u : Strand d W) : Convex (area d W) := by
  intro t; rw [← slopes,u.diff,u.diff];have := u.down t;omega

theorem Strand.positive (u : Strand d W) (t : Int) : 0≤area d W t := by
  unfold area;rw [←allZero (d-t).toNat];apply sum_mono;intro i _;exact u.bottom _

theorem area_mono (b : ∀ t, W t≤V t) (d t : Int) : area d W t≤area d V t := by
  apply sum_mono; intro i _;exact b _

theorem area_eq (x : Strand d W) (a : ∀ t, d≤t → F t=0)
    (e : ∀ t, q F t=W t) : area d W=F := by
  funext t
  by_cases g : d≤t
  · rw [rim_empty g,a _ g]
  apply step_right (P:=fun i => area d W i=F i) (y:=d) (by omega)
    (by rw [rim_empty (by omega),a _ (by omega)])
  intro i _ _ ih
  have u := x.diff i
  have z := e i
  unfold q at *;omega

theorem area_step (a : Strand d W) (b : Strand d V) (s : z<d)
    (g : ∀ t, V t=W t + if t=z+1 then 1 else 0) :
    area d V=lift (area d W) z := by
  apply area_eq b
  · intro t h;unfold lift;rw [rim_empty h];omega
  intro t;rw [lifted,a.diff,g]

structure Ribbon (d h : Int) (F : Pot) : Prop where
  high : h≤d
  low : 1≤h
  flat : ∀ t, d≤t → F t=0
  small : ∀ t, 0≤q F t ∧ q F t≤2*h-1
  stable : ∀ t, 0≤curl F t ∧ curl F t≤1

theorem Ribbon.none (v : Ribbon d h F) (u : d<t) : q F t=0 := by
  unfold q;rw [v.flat _ (by omega),v.flat _ (by omega)];omega

theorem Ribbon.crest (v : Ribbon d h F) : Strand d (crest d h F) := by
  have w := v.low;have j := v.high
  constructor
  · intro t;unfold PaidRibbon.crest;omega
  · intro t;have := (v.stable t).1;have := slopes F t;unfold PaidRibbon.crest;omega
  · intro t g;unfold PaidRibbon.crest;omega

theorem Ribbon.lock (v : Ribbon d h F) : Strand d (lock h F) := by
  have w := v.low;have j := v.high
  constructor
  · intro t;unfold PaidRibbon.lock;omega
  · intro t;have := (v.stable t).1;have := slopes F t;unfold PaidRibbon.lock;omega
  · intro t g;unfold PaidRibbon.lock;rw [v.none g];omega

#print axioms area_step
#print axioms Ribbon.crest
#print axioms Ribbon.lock
end PaidRibbon
