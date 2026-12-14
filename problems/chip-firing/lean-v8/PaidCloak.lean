import PaidWings
namespace PaidCloak
open PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}

theorem reflected (u : Match h F G) (i : Int) : curl F i=curl G (-i) := by
  rw [←slopes,←slopes]
  have a := u i;have v := u (i+1)
  rw [show 1-(i+1)= -i by omega] at v
  rw [show 1-i= -i+1 by omega] at a;omega

theorem blank (u : Match h F G) (w : Ribbon b h G) (i : Int) :
    ∃ t, t<i ∧ curl F t≤0 := by
  let t := min (i-1) (-b-1)
  have a : t<i ∧ b< -t := by unfold t;omega
  refine ⟨t,a.1,?_⟩
  rw [reflected u,←slopes,w.none a.2,w.none (by omega)];omega

theorem cloak (m0 : Match h F G) (w : Ribbon b h G) (v : Ribbon d h F)
    (a : ∀ t, A t≤F t) : ∃ i, Shadow A d i F := by
  obtain ⟨t,lo,o⟩ := blank m0 w (d+1)
  have main : ∀ j, t≤j → j≤d →
      ∃ i, i≤j ∧ curl F i≤0 ∧ ∀ x, i<x → x≤j → curl F x=1 := by
    intro j lj hi
    apply step_left (P:=fun z => ∃ i, i≤z ∧ curl F i≤0 ∧ ∀ x, i<x → x≤z → curl F x=1)
      lj ⟨t,by omega,o,by intro;omega⟩
    intro y r e ih
    by_cases h1 : curl F (y+1)≤0
    · exact ⟨y+1,by omega,h1,by intro;omega⟩
    obtain ⟨i,hx,hy,hz⟩ := ih
    refine ⟨i,by omega,hy,?_⟩
    intro x ix jx
    by_cases k : x=y+1
    · rw [k]; have := v.stable (y+1);omega
    exact hz x ix (by omega)
  obtain ⟨j,jd,hole,run⟩ := main d (by omega) (by omega)
  have all : ∀ x, j≤x → F x=roof d x ∧ q F (x+1)=d-x ∨ d<x ∧ F x=roof d x := by
    intro x jx
    by_cases g : d<x
    · exact Or.inr ⟨g,by rw [v.flat _ (by omega),PaidRoof.zero (by omega)]⟩
    left
    apply step_right (P:=fun i => F i=roof d i ∧ q F (i+1)=d-i) (y:=d) (by omega)
      (by rw [v.flat _ (by omega),PaidRoof.zero (by omega),v.none (by omega)];omega)
    intro i a b ih
    have c := run i (by omega) b
    have q1 := slopes F i
    rw [show i-1+1=i by omega,roof_up]
    have e : F (i-1)=F i+q F i := by unfold q;omega
    omega
  have e := all j (Int.le_refl _)
  have g : ∀ x, x<j → F x<roof d x := by
    intro x lt
    have c := slopes F j
    have g : q F j<d-j+1 := by omega
    apply step_right (P:=fun i => F i<roof d i) (y:=j-1) (by omega) (by
      rw [roof_up]; have z : F (j-1)=F j+q F j := by unfold q;omega
      omega)
    intro i f z ih
    rw [roof_up]
    have r := rays v (show i≤j by omega)
    have y : F (i-1)=F i+q F i := by unfold q;omega
    omega
  refine ⟨j+1,by omega,a,?_,fun i => (v.stable i).2,blank m0 w,?_,?_⟩
  · intro i;by_cases hi : i<j
    · have := g i hi;omega
    have := all i (by omega);omega
  · intro i p;have := all i (by omega);omega
  · intro i p;exact g i (by omega)

theorem choose_shift (m0 : Match h F G) (w : Ribbon b h G) (v : Ribbon d h F)
    (a : ∀ t, A t≤F t) (c : Convex A) (n : ∀ t, 0≤A t)
    (a1 : 1≤curl A y) :
    ∃ z, z≤d ∧ curl F z=1 ∧ curl F (z-1)=0 ∧ (∀ t, z≤t → t≤y → curl F t=1) ∧
      (∀ t, lower A y t ≤ lower F z t) := by
  obtain ⟨i,s⟩ := cloak m0 w v a
  have cv : Convex F := fun t => (v.stable t).1
  obtain ⟨z,_,zz,q,b0,e⟩ := PaidConvex.choose s (step_high s a1 n) (n d) c cv a1
  refine ⟨z,zz,?_,?_,q.run,e⟩
  · have t := b0 z;rw [lower_curl] at t;have := v.stable z;omega
  · have := q.hole;have := cv (z-1);omega

theorem shift_match (m0 : Match h F G) (z : Int) :
    Match h (lower F z) (lift G (-z)) := by
  intro t;rw [lowered,lifted];have := m0 t;omega

theorem shifted (m0 : Match h F G) (v : Ribbon d h F)
    (z1 : z≤d) (c : curl F z=1) (e : curl F (z-1)=0)
    (j : ∀ t, z≤t → t≤y → curl F t=1) :
    Ribbon d h (lower F z) ∧ Gain G (min (-y) (-z)) (-z) := by
  have a := (v.small z).1
  have b := (v.small (z+1)).1
  have v1 := slopes F z
  constructor
  · refine ⟨v.high,v.low,?_,?_,?_⟩
    · intro t ht;unfold lower;rw [v.flat t ht];omega
    · intro i;rw [lowered];by_cases g : i=z
      · subst i;have := v.small z;omega
      have := v.small i;omega
    · intro t;rw [lower_curl]
      by_cases g : t=z-1
      · subst t;omega
      by_cases h : t=z
      · subst t;omega
      have := v.stable t;omega
  · refine ⟨by omega,?_,?_⟩
    · intro t a b
      have f := reflected m0 (-t)
      rw [Int.neg_neg] at f
      by_cases hi : -t≤y
      · have := j (-t) (by omega) hi;omega
      rw [show -t=z by omega] at f;omega
    · rw [show -z+1= -(z-1) by omega,←reflected m0,e]


#print axioms choose_shift
#print axioms shifted
end PaidCloak
