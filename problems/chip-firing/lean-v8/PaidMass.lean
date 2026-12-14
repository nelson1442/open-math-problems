import PaidPhysical
namespace PaidMass
open PaidPhysical PaidTerminal
abbrev Clock := Int → Int

def atSite (S : Conf) (j : Int) (x : Nat) : Int := if S x=j then 1 else 0
def mass (n : Nat) (S : Conf) (j : Int) := total n (atSite S j)
def drop (R : Clock) (j : Int) : Clock := fun i => R i - (if i=j then 1 else 0)
def width (m : Nat) (i : Int) : Int := min i (2*(m:Int)-i)
def stable (m : Nat) (i : Int) : Int := if 0≤i ∧ i≤2*(m:Int) then 1 else 0
def force (m : Nat) (R : Clock) (i : Int) : Int :=
  stable m i + 2*R i - R (i-1) - R (i+1)

def tri : Nat → Int
  | 0 => 0
  | q+1 => tri q + (q+1:Nat)
def triangle (x : Int) := tri x.toNat
def initial (m : Nat) : Clock := fun i => triangle (width m i)
def center (m : Nat) : Conf := fun _ => m

variable {n m x y : Nat} {i j : Int} {S T : Conf} {R : Clock}

theorem sum_mono {f g : Nat → Int} (u : ∀ i, i<n → f i ≤ g i) :
    total n f ≤ total n g := by
  have d := sum_nonpos (f:=fun i => f i - g i) (n:=n) (by
    intro i h
    have t := u i h
    change f i - g i ≤ 0
    omega)
  rw [minus] at d
  omega

theorem has_pair (u : Legal n j S T x y) : 2 ≤ mass n S j := by
  have xy := u.lt
  have yn := u.bound
  have t : total n (fun z => spike x 1 z + spike y 1 z) ≤ total n (atSite S j) := by
    apply sum_mono
    intro z _
    by_cases a : z=x
    · subst z; simp [spike,atSite,u.l,show x≠y by omega]
    by_cases b : z=y
    · subst z; simp [spike,atSite,u.r,a]
    · simp only [spike,atSite,a,b,if_false]; omega
  rw [plus,one,one,if_pos yn,if_pos (show x<n by omega)] at t
  unfold mass
  omega

def diff (j i : Int) : Int :=
  (if i=j-1 then 1 else 0) + (if i=j+1 then 1 else 0) - (if i=j then 2 else 0)

theorem fired (u : Legal n j S T x y) (i : Int) : mass n T i = mass n S i + diff j i := by
  have xy := u.lt
  have yn := u.bound
  let lo : Int := (if i=j-1 then 1 else 0) - (if i=j then 1 else 0)
  let hi : Int := (if i=j+1 then 1 else 0) - (if i=j then 1 else 0)
  have t : total n (atSite T i) =
      total n (fun z => (atSite S i z + spike x lo z) + spike y hi z) := by
    apply PaidTerminal.ext
    intro z hz
    simp only [spike,atSite,u.move z hz]
    by_cases a : z=x
    · subst z; simp only [u.l,if_true,show x≠y by omega,if_false,lo]; omega
    by_cases b : z=y
    · subst z; simp only [u.r,a,if_false,if_true,hi]; omega
    · simp [a,b]
  rw [plus,plus,one,one,if_pos yn,if_pos (show x<n by omega)] at t
  unfold mass diff
  unfold lo hi at t
  omega

theorem force_drop (m : Nat) (R : Clock) (j i : Int) :
    force m (drop R j) i = force m R i + diff j i := by
  unfold force drop diff
  omega

theorem tri_up (x : Int) (hx : 0 ≤ x) : triangle (x+1) = triangle x + (x+1) := by
  unfold triangle
  rw [show (x+1).toNat=x.toNat+1 by omega,tri]
  omega

theorem tri_base (x : Int) (hx : x ≤ 0) : triangle x = 0 := by
  unfold triangle
  rw [show x.toNat=0 by omega,tri]

theorem tri_bound (x : Int) : 0 ≤ triangle x ∧ x ≤ triangle x := by
  have h : ∀ q : Nat, (q:Int) ≤ tri q := by
    intro q
    induction q with
    | zero => rw [tri]; omega
    | succ q ih => rw [tri]; omega
  unfold triangle
  have u := h x.toNat
  omega

theorem force_initial (m : Nat) (i : Int) :
    force m (initial m) i = if i=m then ((2*m+1:Nat):Int) else 0 := by
  unfold force initial stable
  by_cases c : i=(m:Int)
  · subst i
    by_cases z : m=0
    · subst m; decide
    rw [if_pos rfl,if_pos (by omega)]
    rw [show width m m=m by unfold width; omega,
      show width m ((m:Int)-1)=(m:Int)-1 by unfold width; omega,
      show width m ((m:Int)+1)=(m:Int)-1 by unfold width; omega]
    have t := tri_up ((m:Int)-1) (by omega)
    rw [show (m:Int)-1+1=m by omega] at t
    omega
  rw [if_neg c]
  by_cases b : 0< i ∧ i<2*(m:Int)
  · rw [if_pos (by omega)]
    have w : 0<width m i := by unfold width; omega
    have t := tri_up (width m i) (by omega)
    have u := tri_up (width m i-1) (by omega)
    rw [show width m i-1+1=width m i by omega] at u
    by_cases l : i<m
    · rw [show width m (i-1)=width m i-1 by unfold width; omega,
          show width m (i+1)=width m i+1 by unfold width; omega]; omega
    · rw [show width m (i-1)=width m i+1 by unfold width; omega,
          show width m (i+1)=width m i-1 by unfold width; omega]; omega
  by_cases z : i=0
  · subst i
    rw [if_pos (by omega),show width m 0 = 0 by unfold width; omega,
        show width m (0-1) = -1 by unfold width; omega,
        show width m (0+1) = 1 by unfold width; omega]
    decide
  by_cases w : i=2*(m:Int)
  · rw [if_pos (by omega),show width m i=0 by unfold width; omega,
        show width m (i-1)=1 by unfold width; omega,
        show width m (i+1)= -1 by unfold width; omega]
    decide
  rw [if_neg (by omega),tri_base _ (by unfold width; omega),
    tri_base _ (by unfold width; omega),tri_base _ (by unfold width; omega)]
  decide

theorem center_mass (m n : Nat) (i : Int) :
    mass n (center m) i = if i=m then (n:Int) else 0 := by
  unfold mass
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,atSite,center]; omega

theorem start (m : Nat) (i : Int) :
    mass (2*m+1) (center m) i = force m (initial m) i := by
  rw [center_mass,force_initial]

#print axioms has_pair
#print axioms fired
#print axioms force_drop
#print axioms start
end PaidMass
