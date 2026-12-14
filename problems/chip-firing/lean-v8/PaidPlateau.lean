import PaidCapacity
namespace PaidPlateau
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity
open PaidTerminal (total allZero plus)

variable {m k i n : Nat} {S : Conf} {l : Bool} {x t : Int} {Q : Clock}
  {es : List Event}

theorem strictly {f g : Nat → Int} (a : ∀ z, z<n → f z≤g z)
    (a' : i<n) (b : f i<g i) : total n f<total n g := by
  have g' : total n (fun z => f z+spike i 1 z)≤total n g := by
    apply sum_mono
    intro z h
    have y := a z h
    unfold spike
    by_cases w : z=i
    · subst z; simp; omega
    · simp [w]; omega
  rw [plus,one,if_pos a'] at g'
  omega

theorem ray_desc (m k : Nat) (l : Bool) (S : Conf) (t : Int) :
    ray m k l S (t+1)≤ray m k l S t := by
  apply sum_mono
  intro z _
  by_cases a : Low l k z <;> simp [a] <;> omega

theorem ray_drop (a : i<2*m+1) (z : S i=site m l t) (lo : Low l k i) :
    ray m k l S (t+1)<ray m k l S t := by
  apply strictly (i:=i) _ a
  · simp [lo,z,along_inv] <;> omega
  · intro j _
    by_cases g : Low l k j <;> simp [g] <;> omega

theorem capdiff (x : Int) (a : 1≤x) (b : x≤D m k l) :
    cap (rank (2*m+1) k l) (x-2)≤triangle (D m k l-(x-1))+(D m k l-x+2) := by
  by_cases z : x=1
  · subst x
    rw [negative _ (by omega),show (1:Int)-2= -1 by omega,Int.mul_neg,Int.mul_one,
      show (1:Int)-1=0 by omega,Int.sub_zero]
    have u := backward (D m k l)
    unfold D at *
    rw [show rank (2*m+1) k l/2+(-1)=rank (2*m+1) k l/2-1 by omega]
    omega
  · rw [cap,if_pos (by omega)]
    have v := tri_up (D m k l-(x-1)) (by omega)
    rw [show rank (2*m+1) k l/2-(x-2)=D m k l-(x-1)+1 by unfold D; omega]
    omega

/-- The site one step inwards of a C surplus carries no selected chip,
    even if the surplus occurs before its designated import time. -/
theorem hole (p : Schedule m S Q es) (h : k≤2*m+1) (s : Surplus m k l S Q x)
    (a : i<2*m+1) (z : S i=site m l (x-1)) : ¬Low l k i := by
  intro lo
  have drop := ray_drop a z lo
  rw [show x-1+1=x by omega] at drop
  have r := PaidEnvelope.slope m k l S (x-1)
  rw [show x-1-1=x-2 by omega] at r
  have w := (saturation p h s).2.2.1
  have y := bounded p l h (x-2)
  have b := capdiff x s.pos s.span
  have q := s.pop
  omega

theorem plateau (p : Schedule m S Q es) (h : k≤2*m+1) (s : Surplus m k l S Q x)
    (lo : x≤t) (hi : t≤D m k l) :
    H m k l S Q (t-1)=0 ∧ H m k l S Q t=0 := by
  obtain ⟨a,b,_,_⟩ := saturation p h s
  have pos := s.pos
  have d := s.outer
  have edge : 0≤H m k l S Q (D m k l) := by
    have v := outward_debt p.valid l (by omega) s.span (by omega)
    unfold H
    rw [head p l h (by omega),tri_base _ (by omega)]
    omega
  suffices aux : ∀ j : Nat, x+j≤D m k l →
      H m k l S Q (x+j-1)=0 ∧ H m k l S Q (x+j)=0 by
    have c := aux (t-x).toNat (by omega)
    rw [show x+((t-x).toNat:Int)=t by omega] at c
    exact c
  intro j
  induction j with
  | zero => intro; simpa using And.intro a b
  | succ j ih =>
    intro v
    obtain ⟨z,y⟩ := ih (by omega)
    have c := concave p.valid l h (x:=x+j) (by omega) (by omega)
    rw [show x+↑(j+1:Nat)=x+j+1 by omega] at v ⊢
    apply flat v _ edge (fun _ _ _ => concave p.valid l h (by omega) (by omega))
    all_goals rw [show x+j+1-1=x+j by omega]; omega

theorem foot (p : Schedule m S Q es) (h : k≤2*m+1) (s : Surplus m k l S Q x) :
    debt m l Q (D m k l)=0 := by
  have u := (plateau p h s s.span (Int.le_refl _)).2
  unfold H at u
  rw [head p l h (by omega),tri_base _ (by omega)] at u
  omega

/-- Every present chip strictly between the endpoints of the flat
    segment has to be selected: its curvature defect is zero. -/
theorem all_low (p : Schedule m S Q es) (h : k≤2*m+1) (s : Surplus m k l S Q x)
    (lo : x≤t) (hi : t<D m k l) (a : i<2*m+1) (z : S i=site m l t) : Low l k i := by
  by_cases e : Low l k i
  · exact e
  obtain ⟨b,c⟩ := plateau p h s lo (by omega)
  have u := (plateau p h s (t:=t+1) (by omega) (by omega)).2
  have r := rank_ok _ _ l h
  have g := second p.valid l (x:=t) (by have := s.pos; omega) (by unfold D at hi; omega)
  have w : P m k l S (t-1)+P m k l S (t+1)-2*P m k l S t <
      mass (2*m+1) S (site m l t) := by
    rw [folded]
    apply strictly (i:=i) _ a
    · simp [atSite,z,e]
    · intro y _
      unfold atSite; omega
  have v := lap (D m k l-t)
  rw [if_pos (by omega)] at v
  unfold H at b c u
  rw [show D m k l-(t-1)=D m k l-t+1 by omega] at b
  rw [show D m k l-(t+1)=D m k l-t-1 by omega] at u
  omega

#print axioms hole
#print axioms plateau
#print axioms foot
#print axioms all_low
end PaidPlateau
