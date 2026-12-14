import PaidLatched
namespace PaidWings
open PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}

def Match (h : Int) (F G : Pot) := ∀ t, q F t+q G (1-t)=2*h-1
theorem Match.swap (v : Match h F G) : Match h G F := by
  intro t;have a := v (1-t);rw [show (1:Int)-(1-t)=t by omega] at a;omega

theorem Match.locked (v : Match h F G) (z : Ribbon b h G) (d : h<b)
    (g : 1≤q G b) : Locked h F := by
  intro t lo
  have a := v t;have i := (rays z (show 1-t≤b by omega)).1;omega

inductive Step (A F : Pot) : Pot → Pot → Prop
 | quiet {A' F'} : (∀ i, A' i≤A i) → (∀ i, q F' i≤q F i) → Step A F A' F'
 | self {A' y} : 2≤curl A y → (∀ i, A' i=A i+(if y=i then 1 else 0)) → Step A F A' F
 | mixed {y z} : Gain F y z → 1≤curl A y → Step A F (lower A y) (lift F z)

structure Wing (d h : Int) (A F : Pot) : Prop where
  room : h<d
  rib : Ribbon d h F
  cv : Convex A
  nonneg : ∀ t, 0≤A t
  bounded : ∀ t, A t≤roof (d-h) t

theorem Step.start (s : Step A F B F') (p : Wing d h A F) (w : Wing d h B F')
    (u : Cold d h A F) : Cold d h B F' := by
  cases s with
  | quiet a b =>
    apply Within.down u a
    intro i;have r := b i;unfold crest;omega
  | self a b => exact Within.self u p.rib.crest a b
  | mixed g _ => exact cold_shift p.rib w.rib p.bounded p.cv u g

theorem Step.keep (s : Step A F B F') (p : Wing d h A F) (w : Wing d h B F')
    (m : Locked h F) (u : Held d h A F) : Held d h B F' := by
  cases s with
  | quiet a b =>
    apply Within.down u a
    intro i;have r := b i;unfold lock;omega
  | self a b => exact Within.self u p.rib.lock a b
  | mixed g a => exact held_shift p.rib w.rib p.cv u m g a

theorem Wing.high (p : Wing d h A F) (a : 1≤curl A y) : y≤d-h := by
  have z : ∀ t, d-h≤t → A t=0 := by
    intro t v;have u := p.bounded t;rw [PaidRoof.zero v] at u;have := p.nonneg t;omega
  by_cases g : d-h<y
  · unfold curl at a;rw [z _ (by omega),z _ (by omega),z _ (by omega)] at a;omega
  omega

theorem Step.born (s : Step A F B F') (p : Wing d h A F) (w : Wing d h B F')
    (a : q F d=0) (g : 1≤q F' d) : h≤q F' 1 := by
  cases s with
  | quiet _ z => have := z d;omega
  | self => omega
  | @mixed y z mv c =>
    rw [lifted] at g
    have eq : d=z+1 := by omega
    have j := mv.total (Int.le_refl _) (by have := mv.high;omega)
    have ux := p.high c
    have r := p.room
    have lo := p.rib.low
    rw [←eq] at j
    have e := rays p.rib (x:=y) (t:=d-h) ux
    have n := (rays p.rib (show 1≤d-h by omega)).1
    have pos := (w.rib.small 1).1
    rw [lifted];omega

def Mirror (d b h : Int) (A B F G : Pot) : Prop :=
  Cold d h A F ∧ Cold b h B G ∧
  (1≤q G b → Held d h A F) ∧ (1≤q F d → Held b h B G)

theorem Mirror.swap (t : Mirror d b h A B F G) : Mirror b d h B A G F :=
  ⟨t.2.1,t.1,t.2.2.2,t.2.2.1⟩

theorem Mirror.gate (old : Mirror d b h A B F G)
    (p : Wing d h A F) (r : Wing b h B G) (w : Wing d h V F') (z : Wing b h W G')
    (sa : Step A F V F') (sb : Step B G W G') (turn : q F' d≤q F d ∨ q G' b≤q G b)
    (prev : Match h F G) (now : Match h F' G') (hit : 1≤q G' b) :
    Held d h V F' := by
  by_cases prior : 1≤q G b
  · exact sa.keep p w (prev.locked r.rib r.room prior) (old.2.2.1 prior)
  have gap : q G b=0 := by have := (r.rib.small b).1;omega
  have z1 : q F' d=0 := by
    have := (w.rib.small d).1
    by_cases t1 : 1≤q F' d
    · have a : 1≤q F d := by omega
      have t := sb.keep r z (prev.swap.locked p.rib p.room a) (old.2.2.2 a)
      have v := excludes z.rib (z.nonneg _) (now.swap.locked w.rib w.room t1) t
      omega
    omega
  have a := sb.born r z gap hit
  have c := now 0
  rw [show (1:Int)-0=1 by omega] at c
  exact enter w.rib (sa.start p w old.1) z1 (by omega)

theorem Mirror.next (old : Mirror d b h A B F G)
    (p : Wing d h A F) (r : Wing b h B G) (w : Wing d h V F') (z : Wing b h W G')
    (sa : Step A F V F') (sb : Step B G W G') (turn : q F' d≤q F d ∨ q G' b≤q G b)
    (prev : Match h F G) (now : Match h F' G') :
    Mirror d b h V W F' G' :=
  ⟨sa.start p w old.1,sb.start r z old.2.1,
    old.gate p r w z sa sb turn prev now,
    old.swap.gate r p z w sb sa (Or.symm turn) prev.swap now.swap⟩

#print axioms Step.born
#print axioms Mirror.next
end PaidWings
