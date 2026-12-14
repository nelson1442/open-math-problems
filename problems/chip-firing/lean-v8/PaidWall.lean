import PaidIncoming
namespace PaidWall
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidProfile PaidFlux PaidBirth PaidChain PaidRays PaidSlice
  PaidFront PaidRecords PaidArmReduction
open scoped Classical

variable {m k a b : Nat} {S T : Conf} {l : Bool} {x t j p r : Int} {Q R : Clock}
  {es fs : List Event} {e : Event}

/-- Include the instant after the inner site is fired, not only C times. -/
def Wall (m k : Nat) (l : Bool) (S : Conf) (Q : Clock) : Prop :=
  ∀ x, 0<x → x≤D m k l → debt m l Q x=1 →
    -1≤debt m l Q (x-1) → debt m l Q (x-1)≤0 → ray m k l S x≤D m k l-x+1

theorem initial_wall (m k : Nat) (l : Bool) : Wall m k l (center m) (initial m) := by
  intro x a b _ _ _
  have q : ray m k l (center m) x=0 := by
    rw [← PaidTerminal.allZero (2*m+1)]
    apply PaidTerminal.ext
    intro i _
    cases l <;> simp [along,center,show ¬x≤0 by omega]
  omega

theorem exact_surplus (q : Schedule m S Q es) (h : k≤2*m+1)
    (a : 0<x) (b : x≤D m k l) (v : debt m l Q x=1)
    (w : debt m l Q (x-1)=0) (s : D m k l-x+1<ray m k l S x) :
    Surplus m k l S Q x := by
  have c := capacity q l h a b (by omega) (by omega)
  exact ⟨a,b,w,v,by omega⟩

theorem outer_safe (p : Schedule m S Q es) (u : Legal (2*m+1) j S T a b)
    (q : Schedule m T (drop Q j) fs) (h : k≤2*m+1) (a' : 0<x) (b' : x≤D m k l)
    (w : debt m l (drop Q j) x=1) (v : debt m l (drop Q j) (x-1)≤0)
    (z : j=site m l x) : ray m k l T x≤D m k l-x+1 := by
  subst j
  have f := w
  rw [drop_debt,if_pos rfl] at f
  have g := neighbor p.valid l x a'
  have v' := v
  rw [drop_debt,if_neg (by omega)] at v'
  have eq : debt m l (drop Q (site m l x)) (x-1)=0 := by
    rw [drop_debt,if_neg (by omega)]; omega
  by_cases hi : D m k l-x+1<ray m k l T x
  · exact (no_outer p u q h (exact_surplus q h a' b' w eq hi)).elim
  · omega

theorem core_step (p : Schedule m S Q es) (u : Legal (2*m+1) j S T a b)
    (q : Schedule m T (drop Q j) fs) (h : k≤2*m+1) (a' : 0<x) (b' : x≤D m k l)
    (w : debt m l (drop Q j) x=1) (v : debt m l (drop Q j) (x-1)=0)
    (z : j=site m l (x-1)) (ih : Wall m k l S Q)
    (g : x=1 → ¬Surplus m k l T (drop Q j) x) : ray m k l T x≤D m k l-x+1 := by
  subst j
  by_cases hi : D m k l-x+1<ray m k l T x
  · have s := exact_surplus q h a' b' w v hi
    have nz : x≠1 := fun r => g r s
    have c := inner_transfer p u q h (by omega) (by rw [show x-1+1=x by omega]; exact s)
    have d := ih (x-1) (by omega) (by omega) c.1 c.2.1 c.2.2.1
    omega
  · omega

theorem layer_step (p : Schedule m S Q es) (u : Legal (2*m+1) e.site S T e.low e.high)
    (ad : Admits m Q es e) (f : Before e es) (h : k≤2*m+1)
    (a' : 0<x) (b' : x≤D m k l)
    (w : debt m l (drop Q e.site) x=1) (v : debt m l (drop Q e.site) (x-1)= -1)
    (z : e.site=site m l (x-1)) (ih : Wall m k l S Q) (g : Eligible m k l (x-1)) :
    ray m k l T x≤D m k l-x+1 := by
  rw [z,drop_debt,if_neg (by omega)] at w
  rw [z,drop_debt,if_pos rfl] at v
  have d := ih x a' b' (by omega) (by omega) (by omega)
  have hm := D_bounds m k l h
  have t := PaidIncoming.bound p u ad f z h g (by omega) (by omega)
    (by unfold debt at v; omega)
    (by rw [show x-1+1=x by omega]; unfold debt at w; omega)
    (by rw [show x-1+1=x by omega]; omega)
  rw [show x-1+1=x by omega] at t
  omega

theorem step (p : Schedule m S Q es) (u : Legal (2*m+1) e.site S T e.low e.high)
    (ad : Admits m Q es e) (f : Before e es) (h : k≤2*m+1)
    (ih : Wall m k l S Q)
    (exception : ∀ x, 0<x → x≤D m k l → e.site=site m l (x-1) →
      debt m l (drop Q e.site) x=1 → -1≤debt m l (drop Q e.site) (x-1) →
      debt m l (drop Q e.site) (x-1)≤0 →
      (x=1 ∨ ¬Eligible m k l (x-1)) → ray m k l T x≤D m k l-x+1) :
    Wall m k l T (drop Q e.site) := by
  intro x a b w v ve
  have q := Schedule.next e p u ad f
  by_cases z : e.site=site m l x
  · exact outer_safe p u q h a b w ve z
  by_cases z' : e.site=site m l (x-1)
  · by_cases g : x=1 ∨ ¬Eligible m k l (x-1)
    · exact exception x a b z' w v ve g
    · by_cases i : debt m l (drop Q e.site) (x-1)=0
      · exact core_step p u q h a b w i z' ih (fun ex => (g (Or.inl ex)).elim)
      · exact layer_step p u ad f h a b w (by omega) z' ih
          (by by_cases y : Eligible m k l (x-1); exact y; exact (g (Or.inr y)).elim)
  · rw [PaidIncoming.away u k z' z]
    unfold debt drop at *
    simp only [Ne.symm z,Ne.symm z',if_false,Int.sub_zero] at w v ve
    exact ih x a b w v ve

theorem even (p : Schedule m S Q es) (h : k≤2*m+1)
    (ev : rank (2*m+1) k l=2*D m k l) : Wall m k l S Q := by
  have d := D_bounds m k l h
  induction p with
  | start => exact initial_wall _ _ _
  | @next _ _ Q _ e p u ad f ih =>
    apply step p u ad f h ih
    intro x a b z w v ve _
    by_cases y : debt m l (drop Q e.site) (x-1)=0
    · apply core_step p u (.next e p u ad f) h a b w y z ih
      intro eq; subst x
      exact ground_even (.next e p u ad f) h ev
    · apply layer_step p u ad f h a b w (by omega) z ih
      unfold Eligible; omega

theorem excludes (m : Nat) : NoEven m := by
  intro S Q es p k h l ev x s
  have v := even p h ev x s.pos s.span s.outer (by rw [s.inner]; omega) (by rw [s.inner]; omega)
  have z := s.pop
  omega

theorem caps (p : Chain m C) : Limits m C := limits p (excludes _)

theorem reduction (hm : 0<m) (a : ∀ C, Chain m C → Comparisons m C)
    {T : Conf} {shots : List Shot} {π : Nat → Nat}
    (u : Path m T shots) (perm : PaidTerminal.IsPermutation π (2*m+1))
    (settled : ∀ i, i<2*m+1 → T (π i)=i) :
    PaidTerminal.inversions π (2*m+1) ≤ m :=
  PaidArmReduction.reduction hm (condition (excludes m) a) u perm settled

#print axioms outer_safe
#print axioms core_step
#print axioms layer_step
#print axioms step
#print axioms even
#print axioms excludes
#print axioms caps
#print axioms reduction
end PaidWall
