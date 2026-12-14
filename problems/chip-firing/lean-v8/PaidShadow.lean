import PaidRoof
namespace PaidShadow
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidSwitch PaidGeometry PaidCurve
  PaidPlateau PaidFlux PaidRoof
open scoped Classical

/-- A stable upper potential, not a call to unlabelled stabilization.
    u records one plus its leftmost contact with the triangular roof. -/
structure Shadow (A : Pot) (d u : Int) (f : Pot) : Prop where
  band : u≤d+1
  major : ∀ t, A t≤f t
  roofed : ∀ t, f t≤roof d t
  sparse : ∀ t, curl f t≤1
  vacancy : ∀ y, ∃ t, t<y ∧ curl f t≤0
  full : ∀ t, u-1≤t → f t=roof d t
  strict : ∀ t, t<u-1 → f t<roof d t

structure Move (f : Pot) (y z : Int) : Prop where
  hole : curl f (z-1)≤0
  run : ∀ t, z≤t → t≤y → curl f t=1

def pushed (u z : Int) := if z=u then u+1 else u

variable {A B f : Pot} {d u z x t y r v : Int}

theorem shadow_origin {m k : Nat} (l : Bool) (h : k≤2*m+1) :
    let v := rank (2*m+1) k l
    let d := D m k l
    Shadow (P m k l (center m)) d (if v=2*d then 1 else -d) (cap v) := by
  let v := rank (2*m+1) k l
  let d := D m k l
  have a : 0≤v := (rank_ok _ _ _ h).1
  change Shadow (P m k l (center m)) (v/2) (if v=2*(v/2) then 1 else -(v/2)) (cap v)
  refine ⟨by omega,fun t => origin m k l t h,fun t => (diamond a t).1,
    fun t => at_most_one v t a,?_,?_,?_⟩
  · intro y
    let i := min (y-1) (-(v/2)-2)
    have z : i<y ∧ i+1≤ -(v/2) := by unfold i; omega
    refine ⟨i,z.1,?_⟩
    unfold curl
    rw [negative _ (by omega),negative _ (by omega),negative _ (by omega),
      tri_base _ (by omega),tri_base _ (by omega),tri_base _ (by omega),
      Int.mul_sub,Int.mul_add,Int.mul_one]
    omega
  · intro t z
    by_cases b : v=2*(v/2)
    · rw [cap,if_pos (by omega)]; rfl
    · exact (diamond a t).2.2 (by omega) (by omega)
  · intro t z; exact (diamond a t).2.1 (by omega)

theorem Shadow.occ (p : Shadow A d u f) (a : u≤t) (b : t≤d) : curl f t=1 := by
  have q := bend d t
  rw [if_pos b] at q
  unfold curl at *
  rw [p.full _ (by omega),p.full _ (by omega),p.full _ (by omega)]
  exact q

theorem Shadow.hole (p : Shadow A d u f) : curl f (u-1)≤0 := by
  have q := bend d (u-1)
  have v := p.strict (u-1-1) (by omega)
  unfold curl at *
  rw [p.full (u-1+1) (by omega),p.full (u-1) (by omega)]
  omega

theorem Shadow.fixed (p : Shadow A d u f) (major : ∀ t, B t≤f t) : Shadow B d u f :=
  ⟨p.band,major,p.roofed,p.sparse,p.vacancy,p.full,p.strict⟩

theorem Shadow.contact (p : Shadow A d u f) (a : y≤d) (g : 0≤A d) :
    ∃ j, y≤j ∧ j≤d ∧ A j=f j ∧ ∀ i, y≤i → i<j → A i<f i := by
  have w := p.roofed d
  rw [PaidRoof.zero (by omega)] at w
  let P (t : Int) := (∃ j, y≤j ∧ j≤t ∧ A j=f j ∧ ∀ i, y≤i → i<j → A i<f i) ∨
    ∀ i, y≤i → i≤t → A i<f i
  have init : P y := by
    by_cases eq : A y=f y
    · exact Or.inl ⟨y,by omega,by omega,eq,fun _ _ _ => by omega⟩
    · right; intro i s t; rw [show i=y by omega]; have := p.major y; omega
  have z := step_left (P:=P) a init (by
    intro t l b ht
    rcases ht with ⟨j,i,r,e,s⟩|q
    · exact Or.inl ⟨j,i,by omega,e,s⟩
    by_cases eq : A (t+1)=f (t+1)
    · exact Or.inl ⟨t+1,by omega,by omega,eq,fun i h g => q i h (by omega)⟩
    right; intro i h g
    by_cases v : i=t+1
    · rw [v]; have := p.major (t+1); omega
    · exact q i h (by omega))
  rcases z with z|z
  · exact z
  · have := z d a (by omega); omega

theorem Shadow.lastHole (p : Shadow A d u f) (j : Int) :
    ∃ z, z≤j ∧ curl f (z-1)≤0 ∧ ∀ t, z≤t → t<j → curl f t=1 := by
  obtain ⟨v,g,w⟩ := p.vacancy j
  let P (s : Int) := ∃ z, z≤s ∧ curl f (z-1)≤0 ∧ ∀ t, z≤t → t<s → curl f t=1
  have init : P (v+1) := ⟨v+1,by omega,by rwa [show v+1-1=v by omega],fun _ _ _ => by omega⟩
  apply step_left (P:=P) (by omega) init
  intro i _ _ pi
  by_cases h : curl f i≤0
  · exact ⟨i+1,by omega,by rwa [show i+1-1=i by omega],fun _ _ _ => by omega⟩
  obtain ⟨z,lo,hi,r⟩ := pi
  refine ⟨z,by omega,hi,?_⟩
  intro t d e
  by_cases q : t=i
  · rw [q]; have := p.sparse i; omega
  exact r _ d (by omega)

theorem Shadow.choose (p : Shadow A d u f) (a : y≤d) (g : 0≤A d)
    (u' : 1≤curl A y) :
    ∃ z, z≤u ∧ z≤d ∧ Move f y z ∧ ∀ t, lower A y t ≤ lower f z t := by
  obtain ⟨j,i,r,e,s⟩ := p.contact a g
  obtain ⟨z,q,b,c⟩ := p.lastHole j
  have use : z≤u := by
    by_cases t : z>u
    · have := p.occ (t:=z-1) (by omega) (by omega); omega
    omega
  refine ⟨z,use,by omega,⟨b,?_⟩,?_⟩
  · intro t l h
    by_cases n : t<j
    · exact c _ l n
    have eq : t=y := by omega
    subst t
    rw [show j=y by omega] at e
    have w := p.sparse y
    have w1 := p.major (y-1)
    have w2 := p.major (y+1)
    unfold curl at *; omega
  · intro t
    have z1 := p.major t
    unfold lower
    by_cases v : y≤t ∧ t<j
    · have := s t v.1 v.2; omega
    · omega

theorem Shadow.shift (p : Shadow A d u f) (a : z≤u) (b : z≤d)
    (w : Move f y z) (g : ∀ t, B t≤lower f z t) :
    Shadow B d (pushed u z) (lower f z) := by
  have band := p.band
  refine ⟨by unfold pushed; omega,g,?_,?_,?_,?_,?_⟩
  · intro t; have := p.roofed t; unfold lower; omega
  · intro t; rw [lower_curl]
    have v := p.sparse t
    by_cases e : t=z-1
    · subst t; have := w.hole; omega
    · omega
  · intro t
    obtain ⟨i,s,j⟩ := p.vacancy (min t (z-1))
    exact ⟨i,by omega,by rw [lower_curl]; omega⟩
  · intro t k; unfold pushed at k
    have v := p.full t (by omega)
    unfold lower; omega
  · intro t k; unfold pushed at k
    have v := p.roofed t
    by_cases e : t<u-1
    · have := p.strict t e; unfold lower; omega
    · unfold lower; omega

#print axioms Shadow.shift
#print axioms shadow_origin
#print axioms Shadow.choose
end PaidShadow
