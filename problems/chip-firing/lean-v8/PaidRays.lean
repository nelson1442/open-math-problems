import PaidBirth
namespace PaidRays
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidProfile PaidFlux PaidBirth PaidChain
open PaidTerminal (total allZero plus minus)
open scoped Classical

variable {m k : Nat} {S : Conf} {l : Bool} {x t j : Int} {Q : Clock}
  {es : List Event}
def full (m : Nat) (l : Bool) (S : Conf) (x : Int) :=
  total (2*m+1) (fun i => if x≤along m l (S i) then 1 else 0)

theorem ones (n : Nat) : total n (fun _ => 1)=n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih]; omega

theorem full_count (p : Schedule m S Q es) (l : Bool) (a : 1-(m:Int)≤x) (b : x≤m) :
    full m l S x=m-x+1+Q (site m l x)-Q (site m l (x-1)) := by
  cases l
  · have v := prefix_size p (j:=m+x) (by omega) (by omega)
    have eq : full m false S x=(2*m+1:Nat)-val (2*m+1) 0 S (m+x) := by
      unfold val
      rw [Int.natCast_zero,Int.zero_add,← ones (2*m+1),← minus]
      apply PaidTerminal.ext
      intro i _
      simp [along,cost,wt,PaidGapTransfers.delta] <;> omega
    simp only [site,Bool.false_eq_true,if_false,eq,v,show (m:Int)+(x-1)=m+x-1 by omega]
    omega
  · have v := prefix_size p (j:=m-x+1) (by omega) (by omega)
    have eq : full m true S x=val (2*m+1) 0 S (m-x+1) := by
      unfold val
      rw [Int.natCast_zero,Int.zero_add]
      apply PaidTerminal.ext
      intro i _
      simp [along,cost,wt,PaidGapTransfers.delta] <;> omega
    simp only [site,if_true,eq,v,show (m:Int)-(x-1)=m-x+1 by omega,
       show (m:Int)-x+1-1=m-x by omega]

theorem ray_segment (m k : Nat) (l : Bool) (S : Conf) (a : x≤t) :
    ray m k l S x-ray m k l S t≤full m l S x-full m l S t := by
  unfold ray full
  rw [← minus,← minus]
  apply sum_mono
  intro i _
  by_cases g : Low l k i <;> simp [g] <;> omega

theorem dual (S : Conf) (l : Bool) (h : k≤2*m+1) (x : Int) :
    ray m k l S x=rank (2*m+1) k l-full m (!l) S (1-x)+ray m k (!l) S (1-x) := by
  have a := pick (2*m+1) k l 1
  rw [Nat.min_eq_right h,Int.mul_one] at a
  unfold ray full
  rw [← a,← minus,← plus]
  apply PaidTerminal.ext
  intro i _
  cases l <;> simp [along,Low] <;> omega

theorem opposite (m k : Nat) (l : Bool) :
    rank (2*m+1) k (!l)=2*(m:Int)+1-rank (2*m+1) k l ∧ D m k (!l)=m-D m k l := by
  cases l <;> simp [rank,D] <;> omega

theorem flip (m : Nat) (l : Bool) (x : Int) :
    site m (!l) (-x)=site m l x := by
  cases l <;> simp [site] <;> omega

#print axioms full_count
#print axioms ray_segment
#print axioms dual
#print axioms opposite
end PaidRays
