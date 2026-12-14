import PaidErase
namespace PaidSingle
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidChain PaidSlice PaidRecords PaidSlots
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S : Conf} {l : Bool} {x d : Int}
  {Q : Clock} {es : List Event} {C : Track} {e : Point}

theorem complete (p : Chain m C) (a : occurs m C e) (h : isB0 m C e)
    (s : Record m C e k) :
    let x := (m:Int)-e.r+1
    let d := D m k e.left
    rank (2*m+1) k e.left=2*d ∧ x-1<d ∧ P m k e.left (snap C e) (x-1)=roof d (x-1) := by
  obtain ⟨v,lo,hi⟩ := radius_bounds a
  have t := (p.cut lo hi).schedule
  obtain ⟨y,z⟩ := clocks p a
  have h' : ¬isC m C e := fun g => h.2 g.2
  rw [bit,if_neg h'] at z
  rw [bit,if_neg (show ¬e.post=true by rw [h.1]; simp)] at y
  obtain ⟨r,g,b⟩ := s
  unfold margin at b
  rw [bit,if_neg h',identified] at b
  rw [identified] at g
  let x := (m:Int)-e.r+1
  have d : x≤D m k e.left := by unfold D x; omega
  have c := capacity t e.left r v d (by omega) (by omega)
  unfold snap at b g ⊢
  dsimp only
  unfold H roof D at *
  omega

theorem le (p : Chain m C) (a : occurs m C e) (h : isB0 m C e)
    (s : Record m C e k) (v : Record m C e K) :
    rank (2*m+1) K e.left≤rank (2*m+1) k e.left := by
  obtain ⟨_,lo,hi⟩ := radius_bounds a
  have t := (p.cut lo hi).schedule
  obtain ⟨r,i,lo1⟩ := complete p a h s
  obtain ⟨b,j,lo2⟩ := complete p a h v
  unfold snap at lo1 lo2
  by_cases bad : D m k e.left<D m K e.left
  · have x := PaidErase.forbid t s.1 v.1 r b bad i lo1 j; omega
  · omega

theorem singleton (p : Chain m C) (a : occurs m C e) (h : isB0 m C e)
    (s : Record m C e k) (v : Record m C e K) : k=K := by
  have u := le p a h s v
  have g := le p a h v s
  unfold rank at *
  cases el : e.left <;> simp [el] at u g <;> omega

structure Order (m : Nat) (C : Track) : Prop where
  same : ∀ e f, occurs m C e → occurs m C f → e.left=f.left → time f<time e →
    ∀ k t, Record m C e k → Record m C f t → (if e.left then k≤t else t≤k)
  across : ∀ e f, occurs m C e → occurs m C f → e.left=true → f.left=false →
    ∀ k t, Record m C e k → Record m C f t → t≤k

theorem reduction (hm : 0<m) (a : ∀ C, Chain m C → Order m C)
    {T : Conf} {shots : List Shot} {π : Nat → Nat}
    (u : Path m T shots) (perm : PaidTerminal.IsPermutation π (2*m+1))
    (settled : ∀ i, i<2*m+1 → T (π i)=i) :
    PaidTerminal.inversions π (2*m+1) ≤ m := by
  refine PaidWall.reduction hm ?_ u perm settled
  intro C p
  exact ⟨(a C p).same,(a C p).across,fun _ q h _ _ => singleton p q h⟩

#print axioms complete
#print axioms singleton
#print axioms reduction
end PaidSingle
