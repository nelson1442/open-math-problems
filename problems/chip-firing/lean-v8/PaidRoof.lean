import PaidWall
namespace PaidRoof
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidProfile PaidFlux PaidBirth PaidChain PaidRays PaidSlice
  PaidFront PaidRecords PaidArmReduction
open scoped Classical

abbrev Pot := Int → Int
def roof (d : Int) : Pot := fun t => triangle (d-t)
def curl (f : Pot) (t : Int) := f (t-1)+f (t+1)-2*f t
def lower (f : Pot) (z : Int) : Pot := fun t => f t - (if t<z then 1 else 0)

variable {d b u z x t y r v : Int} {f : Pot}

theorem roof_up (d t : Int) : roof d (t-1)=roof d t + max (d-t+1) 0 := by
  have a := backward (d-(t-1))
  rw [show d-(t-1)-1=d-t by omega,show d-(t-1)=d-t+1 by omega] at a
  unfold roof
  rw [show d-(t-1)=d-t+1 by omega]
  exact a

theorem up (d t : Int) : roof d t=roof (d-1) t + max (d-t) 0 := by
  unfold roof
  rw [show d-1-t=d-t-1 by omega]
  exact backward _

theorem zero (p : d≤t) : roof d t=0 := tri_base _ (by omega)
theorem bend (d t : Int) : curl (roof d) t=if t≤d then 1 else 0 := by
  have a := lap (d-t)
  unfold curl roof
  rw [show d-(t-1)=d-t+1 by omega,show d-(t+1)=d-t-1 by omega]
  omega

theorem mono (lt : d≤b) (t : Int) : roof d t≤roof b t := by
  suffices ∀ i : Nat, roof d t≤roof (d+i) t by
    have a := this (b-d).toNat
    rwa [show d+↑(b-d).toNat=b by omega] at a
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have g := up (d+↑(i+1:Nat)) t
    rw [show d+↑(i+1:Nat)-1=d+i by omega] at g
    omega

/-- Extend the triangular envelope past the origin and the reflected
    support. Equality across the reflected half occurs for odd rank. -/
theorem mirror (d : Int) (hi : 0≤d) (lo : 0≤x) :
    roof d x+(2*d+1)*x≤roof d (-x) ∧
    (x≤d+1 → roof d x+(2*d+1)*x=roof d (-x)) ∧
    (d+1<x → roof d x+(2*d+1)*x<roof d (-x)) := by
  suffices ∀ i : Nat, roof d i+(2*d+1)*i≤roof d (-i) ∧
      (i≤d+1 → roof d i+(2*d+1)*i=roof d (-i)) ∧
      (d+1<i → roof d i+(2*d+1)*i<roof d (-i)) by
    have a := this x.toNat
    rwa [show (x.toNat:Int)=x by omega] at a
  intro i
  induction i with
  | zero => simp; omega
  | succ i ih =>
    have q := roof_up d ((i:Int)+1)
    rw [show (i:Int)+1-1=i by omega] at q
    have v := roof_up d (-i)
    rw [show ((i+1:Nat):Int)=i+1 by omega,show -((i:Int)+1)= -i-1 by omega,
      Int.mul_add,Int.mul_one]
    omega

theorem diamond (nn : 0≤v) (t : Int) :
    cap v t ≤ roof (v/2) t ∧
    ((v=2*(v/2) ∧ t<0) ∨ t< -(v/2)-1 → cap v t < roof (v/2) t) ∧
    (v=2*(v/2)+1 → -(v/2)-1≤t → cap v t=roof (v/2) t) := by
  by_cases z : 0≤t
  · rw [cap,if_pos z]
    change roof (v/2) t≤roof (v/2) t ∧ _
    unfold roof; omega
  have q := mirror (v/2) (by omega) (x:= -t) (by omega)
  rw [Int.neg_neg] at q
  rw [negative v (by omega),show triangle (v/2+t)=roof (v/2) (-t) by
    unfold roof; rw [Int.sub_neg]]
  by_cases e : v=2*(v/2)
  · have c : (2*(v/2)+1)* -t= -(v*t)-t := by
      rw [show 2*(v/2)+1=v+1 by omega,Int.mul_neg,Int.add_mul,Int.one_mul]; omega
    omega
  · rw [show 2*(v/2)+1=v by omega,Int.mul_neg] at q
    omega

theorem lower_curl (f : Pot) (z t : Int) :
    curl (lower f z) t=curl f t + (if t=z-1 then 1 else 0) - (if t=z then 1 else 0) := by
  unfold curl lower; omega

theorem step_left {P : Int → Prop} (hi : x≤y) (start : P x)
    (a : ∀ t, x≤t → t<y → P t → P (t+1)) : P y := by
  suffices ∀ n : Nat, x+n≤y → P (x+n) by
    have h := this (y-x).toNat (by omega)
    rwa [show x+↑(y-x).toNat=y by omega] at h
  intro n
  induction n with
  | zero => simpa using fun (_ : x≤y) => start
  | succ n ih =>
    intro h
    rw [show x+↑(n+1:Nat)=x+n+1 by omega]
    exact a _ (by omega) (by omega) (ih (by omega))

theorem step_right {P : Int → Prop} (hi : x≤y) (start : P y)
    (a : ∀ t, x<t → t≤y → P t → P (t-1)) : P x := by
  have p : (fun t => P (-t)) (-y) := by simpa using start
  have q := step_left (P:=fun t => P (-t)) (x:= -y) (y:= -x) (by omega) p (by
    intro t b c h
    rw [show -(t+1)= -t-1 by omega]
    exact a (-t) (by omega) (by omega) h)
  simpa using q

#print axioms mirror
#print axioms diamond
#print axioms lower_curl
end PaidRoof
