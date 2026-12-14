import PaidBudget
namespace PaidProfile
open PaidLineage PaidBudget
open scoped Classical

abbrev Profile := Int → Int

noncomputable def bit (P : Prop) : Int := if P then 1 else 0
noncomputable def roof (x y d : Int) (M : Prop) : Int :=
  max (max (x + (if d<0 then 2 else 0)) (y+(if 0<d then 2 else 0)))
      (1 + (if d=0 then 0 else 1) + bit M)

/-- One oriented upper bound at an output gap of a two-chip sweep.
    x is the slope receiving any payment; y is the opposite slope. -/
noncomputable def bank (x y : Int) (R M : Prop) : Int :=
  max (max (x+2*bit R) y) (1+bit R+bit M)

noncomputable def gate (x y : Int) (R M : Prop) : Int :=
  max (max (x+1) (y+1)) (2+bit (R ∧ M))

noncomputable def edge (x y : Int) (M : Prop) : Int :=
  max (max (x-2) y) (1+bit M)

/-- Normalization at an old interior slot entails both possible orientations. -/
theorem source (x y d : Int) (R M : Prop) (e : d≠0 ↔ R) :
    roof x (y-2) d M ≤ bank x y R M ∧
    roof (y-2) x d M ≤ bank x y R M := by
  unfold roof bank bit
  by_cases r : R
  · have hd := e.mpr r
    simp only [r, if_true]
    omega
  · have hd : d=0 := by
      by_cases t : d=0
      · exact t
      · exact (r (e.mp t)).elim
    simp [r, hd]
    omega

/-- The predecessor is either the first exterior (whose flag is true) or
    a prior sweep output. Its coarse gate charge sees only its original
    rigid source, never an extra batch copied into a free slot. -/
theorem prepare (x y : Int) (R M N : Prop) (copy : R → N → M) :
    bank (x-1) (y+1) R N ≤ gate x y R M := by
  unfold bank gate bit
  by_cases a : R <;> by_cases b : N
  · have m := copy a b
    simp only [a,b,m,if_true,and_self]
    omega
  all_goals simp [a,b] <;> omega

theorem opening (x y : Int) (R M : Prop) (hr : R) :
    edge x y M + 1 ≤ gate x y R M := by
  unfold edge gate bit
  simp only [hr,true_and]
  omega

theorem pair (x y u v : Int) (R M S N O : Prop)
    (hu : u ≤ gate x y R M) (hv : v ≤ bank x y S N)
    (copy : N → O) (carry : R → ¬ S → M → O) :
    max (u-1) v ≤ bank x y S O := by
  have marks : bit (R ∧ M) ≤ bit S + bit O ∧ bit N ≤ bit O := by
    unfold bit
    by_cases o : O
    · simp only [o,if_true]
      omega
    · have n : ¬ N := fun h => o (copy h)
      by_cases s : S
      · simp only [n,o,s,if_true,if_false]; omega
      · have rm : ¬ (R ∧ M) := fun h => o (carry h.1 s h.2)
        simp [rm,n,s,o]
  have sge : 0 ≤ bit S := by unfold bit; omega
  unfold bank at hv ⊢
  unfold gate at hu
  omega

theorem bank_direction (x y : Int) (R M : Prop) :
    bank x y R M = roof x y (if R then -1 else 0) M ∧
    bank x y R M = roof y x (if R then 1 else 0) M := by
  unfold bank roof bit
  by_cases h : R <;> simp [h] <;> omega

/-- Two adjacent pre-meeting prefix profiles. For an empty end the
    corresponding gate is an initial exterior plus one. -/
theorem meet_cap (x y u v w z s : Int) (A B L R M N : Prop)
    (hu : u ≤ gate x y A B)
    (hv : v ≤ gate (y-1) (x+1) L R)
    (hw : w ≤ max (u-1) (if s<0 then v else v-2))
    (hz : z ≤ max (v-1) (if 0<s then u else u-2))
    (leftMark : (if s<0 then L ∧ R else A ∧ B) → M)
    (rightMark : (if 0<s then A ∧ B else L ∧ R) → N) :
    w ≤ roof x y (if s<0 then -1 else 0) M ∧
    z ≤ roof (x+1) (y-1) (if 0<s then 1 else 0) N := by
  have ord : ∀ {P Q : Prop}, (P → Q) → bit P ≤ bit Q := by
    intro P Q f
    by_cases p : P
    · simp [bit,p,f p]
    · simp [bit,p]; omega
  have a : bit (A ∧ B) ≤ 1 := by unfold bit; omega
  have b : bit (L ∧ R) ≤ 1 := by unfold bit; omega
  have m : 0 ≤ bit M := by unfold bit; omega
  have n : 0 ≤ bit N := by unfold bit; omega
  unfold gate at hu hv
  unfold roof
  constructor
  · by_cases h : s<0
    · simp only [h,if_true] at leftMark hw ⊢
      have t := ord leftMark
      omega
    · simp only [h,if_false] at leftMark hw ⊢
      have t := ord leftMark
      omega
  · by_cases h : 0<s
    · simp only [h,if_true] at rightMark hz ⊢
      have t := ord rightMark
      omega
    · simp only [h,if_false] at rightMark hz ⊢
      have t := ord rightMark
      omega

#print axioms source
#print axioms prepare
#print axioms opening
#print axioms pair
#print axioms bank_direction
#print axioms meet_cap
end PaidProfile
