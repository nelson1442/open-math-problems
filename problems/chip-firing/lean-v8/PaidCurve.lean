import PaidTilt
namespace PaidCurve
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry

def debt (m : Nat) (l : Bool) (Q : Clock) (x : Int) : Int :=
  Q (site m l x) - ((m:Int)-x)
def H (m k : Nat) (l : Bool) (S : Conf) (Q : Clock) (x : Int) : Int :=
  P m k l S x - triangle (D m k l-x) + debt m l Q x

variable {m k : Nat} {S : Conf} {l : Bool} {j d x t : Int} {Q : Clock} {es : List Event}

theorem site_shape (m : Nat) (l : Bool) (h : 0≤x) :
    width m (site m l x)=(m:Int)-x := by
  unfold width site; omega

theorem outward_debt (p : Valid m S Q) (l : Bool) (lo : 0≤x) (hi : x≤t)
    (start : 0≤debt m l Q x) : 0≤debt m l Q t := by
  suffices aux : ∀ i : Nat, 0≤debt m l Q (x+i) by
    have b := aux (t-x).toNat
    rw [show x+((t-x).toNat:Int)=t by omega] at b
    exact b
  intro i
  induction i with
  | zero => simpa using start
  | succ i ih =>
    let y := x+((i+1:Nat):Int)
    by_cases g : Q (site m l y)<width m (site m l y)
    · have z := p.slope _ (site m l (x+i)) (by
        unfold adj site y; cases l <;> simp <;> omega) g
      rw [site_shape m l (by unfold y; omega)] at g
      unfold debt at ih
      unfold y at g z
      omega
    · rw [site_shape m l (by unfold y; omega)] at g
      change 0≤debt m l Q y
      unfold debt; omega

theorem second (p : Valid m S Q) (l : Bool) (a : 0<x) (b : x≤m) :
    mass (2*m+1) S (site m l x)=
      1+2*debt m l Q x-debt m l Q (x-1)-debt m l Q (x+1) := by
  rw [p.occ]
  unfold force stable debt
  cases l <;> simp [site] <;>
    simp only [show (m:Int)+(x-1)=(m:Int)+x-1 by omega,
      show (m:Int)+(x+1)=(m:Int)+x+1 by omega,
      show (m:Int)-(x-1)=(m:Int)-x+1 by omega,
      show (m:Int)-(x+1)=(m:Int)-x-1 by omega] <;> omega

theorem concave (p : Valid m S Q) (l : Bool) (h : k≤2*m+1) (a : 0<x) (b : x≤D m k l) :
    H m k l S Q (x-1)+H m k l S Q (x+1) ≤ 2*H m k l S Q x := by
  have r := rank_ok _ _ l h
  have hi : x≤m := by unfold D at b; omega
  have g := second p l a hi
  have w : P m k l S (x-1)+P m k l S (x+1)-2*P m k l S x ≤
      mass (2*m+1) S (site m l x) := by
    rw [folded]
    apply sum_mono
    intro i _
    unfold atSite; omega
  have v := lap (D m k l-x)
  rw [if_pos (by omega)] at v
  unfold H
  rw [show D m k l-(x-1)=D m k l-x+1 by omega,
      show D m k l-(x+1)=D m k l-x-1 by omega]
  omega

/-- Integer concavity: if the first step is nonascending then all
    steps are, hence both endpoints force the first step to be flat. -/
theorem flat {f : Int → Int} (span : x≤d) (start : f (x-1) ≤ 0)
    (finish : 0≤f d) (bend : ∀ t, x≤t → t<d → f (t-1)+f (t+1) ≤ 2*f t)
    (down : f x≤f (x-1)) : f (x-1)=0 ∧ f x=0 := by
  have aux : ∀ i : Nat, x+i≤d → f (x+i)≤f (x+i-1) ∧ f (x+i)≤f x := by
    intro i
    induction i with
    | zero => intro; simp [down]
    | succ i ih =>
      intro h
      obtain ⟨y,z⟩ := ih (by omega)
      have n := bend (x+i) (by omega) (by omega)
      rw [show x+↑(i+1:Nat)-1=x+i by omega,show x+↑(i+1:Nat)=x+i+1 by omega]
      omega
  have t := (aux (d-x).toNat (by omega)).2
  rw [show x+((d-x).toNat:Int)=d by omega] at t
  omega

theorem reach (p : Schedule m S Q es) (l : Bool) (h : k≤2*m+1)
    (a : 0<x) (b : x≤D m k l)
    (left : debt m l Q (x-1)≤0) (right : 0≤debt m l Q x) :
    H m k l S Q (x-1)<H m k l S Q x ∨
    (H m k l S Q (x-1)=0 ∧ H m k l S Q x=0 ∧ debt m l Q (x-1)=0) := by
  have u := bounded p l h (x-1)
  rw [cap,if_pos (by omega)] at u
  change P m k l S (x-1) ≤ triangle (D m k l-(x-1)) at u
  have t : H m k l S Q (x-1)≤0 := by unfold H; omega
  have v : 0≤H m k l S Q (D m k l) := by
    have positive := outward_debt p.valid l (by omega) b right
    have z := nonneg m k l S (D m k l)
    unfold H
    rw [tri_base _ (by omega)]
    omega
  by_cases g : H m k l S Q x ≤ H m k l S Q (x-1)
  · have w := flat b t v (fun _ _ _ => concave p.valid l h (by omega) (by omega)) g
    exact Or.inr ⟨w.1,w.2,by unfold H at w; omega⟩
  · omega

theorem slope_H (m k : Nat) (l : Bool) (S : Conf) (Q : Clock) (b : x≤D m k l) :
    H m k l S Q (x-1)-H m k l S Q x=
      ray m k l S x - (D m k l-x+1) + debt m l Q (x-1)-debt m l Q x := by
  have u := slope m k l S x
  have v := tri_up (D m k l-x) (by omega)
  unfold H
  rw [show D m k l-(x-1)=D m k l-x+1 by omega]
  omega

/-- Includes the saturation equality case for B0 and C, and the
    integral extra unit for any strictly negative inner debt. -/
theorem capacity (p : Schedule m S Q es) (l : Bool) (h : k≤2*m+1)
    (a : 0<x) (b : x≤D m k l)
    (left : debt m l Q (x-1)≤0) (right : 0≤debt m l Q x) :
    ray m k l S x < D m k l-x+1+debt m l Q x-debt m l Q (x-1) ∨
    (ray m k l S x=D m k l-x+1+debt m l Q x ∧ debt m l Q (x-1)=0 ∧
      H m k l S Q (x-1)=0 ∧ H m k l S Q x=0) := by
  have u := reach p l h a b left right
  have w := slope_H m k l S Q b
  omega

#print axioms outward_debt
#print axioms concave
#print axioms flat
#print axioms reach
#print axioms capacity
end PaidCurve
