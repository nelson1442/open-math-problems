import PaidArmReduction
import PaidCurve
namespace PaidCapacity
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidProfile PaidChain PaidCurve PaidSlice PaidRecords PaidArmReduction

/-- Saturation at an incomplete exterior. Restricting to even ranks gives
    the only still-open capacity case. The event is defined at arbitrary
    times, even in the core, rather than only at imports. -/
structure Surplus (m k : Nat) (l : Bool) (S : Conf) (Q : Clock) (x : Int) : Prop where
  pos : 0<x
  span : x≤D m k l
  inner : debt m l Q (x-1)=0
  outer : debt m l Q x=1
  pop : ray m k l S x=D m k l-x+2

variable {m k : Nat} {S : Conf} {l : Bool} {j d x r : Int} {Q : Clock} {es : List Event}
  {C : Track} {e : Point}

theorem radius_bounds (w : occurs m C e) :
    0<(m:Int)-e.r+1 ∧ 0≤ht e ∧ ht e≤m := by
  have a := w.1
  have b := w.2.1
  unfold ht; omega

theorem clocks (p : Chain m C) (u : occurs m C e) :
    let x := (m:Int)-e.r+1
    let Q := (C (ht e)).rem
    debt m e.left Q (x-1)= -(bit (e.post=true)) ∧
    debt m e.left Q x=bit (isC m C e) := by
  obtain ⟨lo,hi,_⟩ := u
  obtain ⟨y,w⟩ := p.step e.r lo hi
  let x := (m:Int)-e.r+1
  have a : width m (site m e.left (x-1))=e.r := by
    rw [site_shape m _ (by unfold x; omega)]
    unfold x; omega
  have b : width m (site m e.left x)=e.r-1 := by
    rw [site_shape m _ (by unfold x; omega)]
    unfold x; omega
  have j := Cut.ready w.enter (i:=site m e.left (x-1)) (by omega)
  have t := Cut.ready w.exit (i:=site m e.left (x-1)) (by omega)
  have s := Cut.ready w.exit (i:=site m e.left x) (by omega)
  have v := (geometry w.enter w.exit w.wave w.batch hi).2 _ b
  have z : exterior m e.r e.left=site m e.left x := by
    unfold exterior A B site x; cases e.left <;> simp <;> omega
  change debt m e.left (C (ht e)).rem (x-1)= -(bit (e.post=true)) ∧
    debt m e.left (C (ht e)).rem x=bit (isC m C e)
  unfold debt ht bit isC pending
  rw [z]
  have eq : (m:Int)-x=e.r-1 := by unfold x; omega
  cases e.post <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,false_and,true_and] <;> omega

theorem saturation (q : Schedule m S Q es) (h : k≤2*m+1)
    (s : Surplus m k l S Q x) :
    H m k l S Q (x-1)=0 ∧ H m k l S Q x=0 ∧
    P m k l S (x-1)=triangle (D m k l-(x-1)) ∧ x<D m k l := by
  obtain ⟨a,b,t,g,w⟩ := s
  have v := capacity q l h a b (by omega) (by omega)
  have nz := nonneg m k l S x
  have lo : D m k l-x≥1 := by
    by_cases e : D m k l=x
    · unfold H at v
      rw [tri_base (D m k l-x) (by omega)] at v
      omega
    · omega
  unfold H at *
  omega

theorem ground_even (q : Schedule m S Q es) (h : k≤2*m+1)
    (ev : rank (2*m+1) k l=2*D m k l) :
    ¬Surplus m k l S Q 1 := by
  intro s
  have v := (saturation q h s).2.2.1
  have d := s.span
  have w := bounded q l h (-1)
  rw [negative _ (by omega),ev,show 2*D m k l/2+(-1)=D m k l-1 by omega,
      Int.mul_neg,Int.mul_one] at w
  have u := PaidEnvelope.slope m k l S 0
  have y := backward (D m k l)
  have b : ray m k l S 1≤ray m k l S 0 := by
    apply sum_mono; intro i _
    by_cases a : Low l k i <;> simp [a] <;> omega
  have z := s.pop
  simp only [Int.sub_self,Int.sub_zero,show (0:Int)-1= -1 by omega] at v u
  omega

def NoEven (m : Nat) : Prop :=
  ∀ S Q es, Schedule m S Q es → ∀ k, k≤2*m+1 → ∀ l,
    rank (2*m+1) k l=2*D m k l → ∀ x, ¬Surplus m k l S Q x

theorem limits (p : Chain m C) (f : NoEven m) : Limits m C := by
  intro e w k h
  obtain ⟨a,b,c⟩ := radius_bounds w
  have t := Cut.schedule (p.cut b c)
  obtain ⟨i,o⟩ := clocks p w
  let x := (m:Int)-e.r+1
  have u : -(1:Int)≤debt m e.left (C (ht e)).rem (x-1) ∧
      debt m e.left (C (ht e)).rem (x-1)≤0 := by
    unfold bit at i; unfold x
    omega
  have y : 0≤debt m e.left (C (ht e)).rem x := by
    unfold x; unfold bit at o; omega
  rw [identified]
  unfold margin snap
  by_cases bound : D m k e.left < x
  · rw [PaidTilt.empty t e.left h bound]; omega
  have z := capacity t e.left h (x:=x) a (by omega) u.2 y
  have no : ¬(rank (2*m+1) k e.left=2*D m k e.left ∧
       debt m e.left (C (ht e)).rem x=1 ∧
       debt m e.left (C (ht e)).rem (x-1)=0 ∧
       ray m k e.left (C (ht e)).pos x=D m k e.left-x+2) := by
    rintro ⟨e1,v,g,q⟩
    exact f _ _ _ t k h e.left e1 x ⟨a,by omega,g,v,q⟩
  have post : bit (isC m C e)=1 → bit (e.post=true)=0 := by
    unfold bit isC; cases e.post <;> simp
  unfold D x at *
  have r : bit (isC m C e)=0 ∨ bit (isC m C e)=1 := by unfold bit; omega
  omega

theorem condition (f : NoEven m) (a : ∀ C, Chain m C → Comparisons m C) :
    ArmTheorem m := fun C p => ⟨limits p f,a C p⟩

#print axioms clocks
#print axioms saturation
#print axioms ground_even
#print axioms limits
#print axioms condition
end PaidCapacity
