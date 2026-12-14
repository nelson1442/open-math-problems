import PaidArm
namespace PaidEnvelope
open PaidArm PaidPhysical PaidMass PaidTerminal PaidSwitch PaidGeometry
open scoped Classical

/-- Outward coordinate and ascending-rank indicator; reflected together. -/
def site (m : Nat) (l : Bool) (x : Int) : Int := if l then (m:Int)-x else (m:Int)+x
def along (m : Nat) (l : Bool) (j : Int) : Int := if l then (m:Int)-j else j-m
def Low (l : Bool) (k i : Nat) : Prop := if l then k≤i else i<k
instance instLow (l : Bool) (k i : Nat) : Decidable (Low l k i) := by
  unfold Low; infer_instance

/-- Positive-part potentials for selected labels at every threshold.
    They do not require a stabilization or a path of paired selected shots. -/
def credit (m k : Nat) (l : Bool) (S : Conf) (t : Int) (i : Nat) : Int :=
  if Low l k i then max (along m l (S i)-t) 0 else 0
def P (m k : Nat) (l : Bool) (S : Conf) (t : Int) :=
  total (2*m+1) (credit m k l S t)
def ray (m k : Nat) (l : Bool) (S : Conf) (x : Int) :=
  total (2*m+1) (fun i => if Low l k i ∧ x ≤ along m l (S i) then 1 else 0)
def D (m k : Nat) (l : Bool) := rank (2*m+1) k l / 2
def cap (v t : Int) : Int :=
  if 0≤t then triangle (v/2-t) else triangle (v/2+t)-v*t

variable {m n k x y : Nat} {S T : Conf} {l : Bool} {t u v j a b : Int}
  {Q : Clock} {es : List Event}

theorem site_inv (m : Nat) (l : Bool) (j : Int) : site m l (along m l j)=j := by
  cases l <;> simp [site,along] <;> omega

theorem along_inv (m : Nat) (l : Bool) (x : Int) : along m l (site m l x)=x := by
  cases l <;> simp [site,along] <;> omega

theorem backward (t : Int) : triangle t=triangle (t-1)+max t 0 := by
  by_cases z : 0<t
  · have a := tri_up (t-1) (by omega)
    rw [show t-1+1=t by omega] at a; omega
  · rw [tri_base _ (by omega),tri_base _ (by omega)]; omega

theorem lap (t : Int) :
    triangle (t-1)+triangle (t+1)-2*triangle t=if 0≤t then 1 else 0 := by
  have a := backward t
  have b := backward (t+1)
  rw [show t+1-1=t by omega] at b
  omega

theorem negative (v : Int) (a : t≤0) : cap v t=triangle (v/2+t)-v*t := by
  by_cases z : t=0
  · subst t; simp [cap]
  · simp [cap,show ¬0≤t by omega]

theorem at_most_one (v t : Int) (nv : 0≤v) :
    cap v (t-1)+cap v (t+1)-2*cap v t ≤ 1 := by
  by_cases z : t=0
  · subst t
    rw [negative _ (by omega)]
    simp [cap,show (0:Int)≤1 by omega,Int.sub_eq_add_neg]
    have a := backward (v/2)
    simp only [Int.sub_eq_add_neg] at a
    omega
  by_cases h : 0<t
  · have a := lap (v/2-t)
    unfold cap
    rw [if_pos (by omega),if_pos (by omega),if_pos (by omega),
        show v/2-(t-1)=v/2-t+1 by omega,show v/2-(t+1)=v/2-t-1 by omega]
    omega
  · have a := lap (v/2+t)
    rw [negative v (by omega),negative v (by omega),negative v (by omega),
      show v/2+(t-1)=v/2+t-1 by omega,show v/2+(t+1)=v/2+t+1 by omega,
      Int.mul_sub,Int.mul_add,Int.mul_one]
    omega

theorem pick (n k : Nat) (l : Bool) (b : Int) :
    total n (fun i => if Low l k i then b else 0) = rank n (min n k) l * b := by
  induction n with
  | zero => simp [total,rank]
  | succ n ih =>
    rw [total,ih]
    by_cases lt : n<k
    · have p : n+1≤k := by omega
      cases l <;> simp [rank,Low,Nat.min_eq_left p,Nat.min_eq_left (Nat.le_of_lt lt),
          lt,show ¬k≤n by omega,Int.add_mul]
    · have p : k≤n := by omega
      cases l <;> simp [rank,Low,Nat.min_eq_right p,Nat.min_eq_right (show k≤n+1 by omega),
          lt,p,Int.sub_mul,Int.add_mul] <;> omega

theorem origin (m k : Nat) (l : Bool) (t : Int) (h : k≤2*m+1) :
    P m k l (center m) t ≤ cap (rank (2*m+1) k l) t := by
  unfold P credit
  simp only [center,show along m l m=0 by cases l <;> simp [along]]
  rw [pick,Nat.min_eq_right h]
  unfold cap
  split
  · rw [show max (0-t) 0=0 by omega,Int.mul_zero]
    exact (tri_bound _).1
  · rw [show max (0-t) 0= -t by omega,Int.mul_neg]
    have z := (tri_bound (rank (2*m+1) k l/2+t)).1
    omega

theorem slope (m k : Nat) (l : Bool) (S : Conf) (x : Int) :
    P m k l S (x-1)-P m k l S x=ray m k l S x := by
  unfold P ray
  rw [← minus]
  apply PaidTerminal.ext
  intro i _
  unfold credit
  by_cases q : Low l k i <;> simp [q] <;> omega

theorem folded (m k : Nat) (l : Bool) (S : Conf) (t : Int) :
    P m k l S (t-1)+P m k l S (t+1)-2*P m k l S t =
      total (2*m+1) (fun i => if Low l k i ∧ S i=site m l t then 1 else 0) := by
  have a := slope m k l S t
  have b := slope m k l S (t+1)
  rw [show t+1-1=t by omega] at b
  rw [show P m k l S (t-1)+P m k l S (t+1)-2*P m k l S t =
      ray m k l S t - ray m k l S (t+1) by omega]
  unfold ray
  rw [← minus]
  apply PaidTerminal.ext
  intro i _
  by_cases h : Low l k i
  · simp only [h,true_and]
    cases l <;> simp [along,site] <;> omega
  · simp [h]

#print axioms at_most_one
#print axioms origin
#print axioms folded
end PaidEnvelope
