import PaidPlateau
namespace PaidFlux
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidProfile
open PaidTerminal (total allZero plus minus)
open scoped Classical

def inner (l : Bool) (a b : Nat) := if l then b else a
def outer (l : Bool) (a b : Nat) := if l then a else b

variable {m k i n a b : Nat} {S T : Conf} {l : Bool} {x t j : Int} {Q : Clock}
  {es : List Event}

theorem inner_low (p : Legal n j S T a b) (g : Low l k (outer l a b)) : Low l k (inner l a b) := by
  have x := p.lt
  cases l <;> simp [Low,inner,outer] at g ⊢ <;> omega

theorem in_bound (p : Legal n j S T a b) (l : Bool) : inner l a b<n := by
  have x := p.lt
  have y := p.bound
  unfold inner; split <;> omega

theorem out_bound (p : Legal n j S T a b) (l : Bool) : outer l a b<n := by
  have x := p.lt
  have y := p.bound
  unfold outer; split <;> omega

theorem emit (p : Legal n (site m l t) S T a b) :
    T (inner l a b)=site m l (t-1) ∧ T (outer l a b)=site m l (t+1) := by
  have x := p.lt
  have y := p.bound
  have u := p.move a (by omega)
  have v := p.move b y
  rw [if_pos rfl] at u
  rw [if_neg (show b≠a by omega),if_pos rfl] at v
  cases l <;> simp [site,inner,outer] at u v ⊢ <;> omega

theorem picked (p : Legal n j S T a b) (l : Bool) :
    S (inner l a b)=j ∧ S (outer l a b)=j ∧ inner l a b≠outer l a b := by
  have x := p.lt
  cases l <;> simp [inner,outer,p.l,p.r] <;> omega

theorem drop_debt (m : Nat) (Q : Clock) (l : Bool) (x t : Int) :
    debt m l (drop Q (site m l t)) x = debt m l Q x - if t=x then 1 else 0 := by
  unfold debt drop
  cases l <;> simp [site] <;> omega

theorem flux (p : Legal (2*m+1) (site m l t) S T a b) (k : Nat) (x : Int) :
    ray m k l T x = ray m k l S x - bit (t=x ∧ Low l k (inner l a b)) +
      bit (t=x-1 ∧ Low l k (outer l a b)) := by
  let f (V : Conf) (i : Nat) : Int := if Low l k i ∧ x≤along m l (V i) then 1 else 0
  let U := inner l a b
  let V := outer l a b
  let r := bit (t=x ∧ Low l k U)
  let s := bit (t=x-1 ∧ Low l k V)
  have sn := in_bound p l
  have bn := out_bound p l
  obtain ⟨u,v,uv⟩ := picked p l
  obtain ⟨w,z⟩ := emit p
  have A : total (2*m+1) (f T)=total (2*m+1)
      (fun y => f S y - spike U r y + spike V s y) := by
    apply PaidTerminal.ext
    intro y yn
    by_cases c : y=U
    · subst y
      unfold spike r U V f bit
      simp only [uv,if_true,if_false,u,w,along_inv]
      by_cases d : Low l k (inner l a b) <;> simp [d] <;> omega
    by_cases d : y=V
    · subst y
      unfold spike s U V f bit
      simp only [Ne.symm uv,if_true,if_false,v,z,along_inv]
      by_cases g : Low l k (outer l a b) <;> simp [g] <;> omega
    · have mn : y≠a ∧ y≠b := by
        unfold U inner at c
        unfold V outer at d
        cases l <;> simp at c d <;> exact ⟨by omega,by omega⟩
      simp [f,spike,c,d,p.move y yn,mn.1,mn.2]
  rw [plus,minus,one,one,if_pos sn,if_pos bn] at A
  exact A

theorem still (p : Legal (2*m+1) (site m l t) S T a b)
    (a1 : t≠x-1) (a2 : t≠x) (s : Surplus m k l T (drop Q (site m l t)) x) :
    Surplus m k l S Q x := by
  obtain ⟨i,g,u,v,w⟩ := s
  rw [drop_debt,if_neg a1] at u
  rw [drop_debt,if_neg a2] at v
  rw [flux p k x] at w
  simp [bit,a1,a2] at w
  exact ⟨i,g,by omega,by omega,w⟩

theorem right_le (p : Legal (2*m+1) (site m l t) S T a b) (k : Nat) :
    ray m k l T (t+1)≤ray m k l S t-1+bit (¬Low l k (outer l a b)) := by
  have eq := flux p k (t+1)
  by_cases lo : Low l k (outer l a b)
  · have lo1 := inner_low p lo
    obtain ⟨u,v,uv⟩ := picked p l
    have q : total (2*m+1) (fun i =>
           (if Low l k i ∧ t+1≤along m l (S i) then 1 else (0:Int)) +
           spike (inner l a b) 1 i + spike (outer l a b) 1 i) ≤ ray m k l S t := by
      apply sum_mono
      intro i _
      by_cases a1 : i=inner l a b
      · subst i; simp [spike,u,along_inv,lo1,uv] <;> omega
      by_cases a2 : i=outer l a b
      · subst i; simp [spike,v,along_inv,lo,a1] <;> omega
      · by_cases g : Low l k i <;> simp [spike,a1,a2,g] <;> omega
    rw [plus,plus,one,one,if_pos (in_bound p l),if_pos (out_bound p l)] at q
    change ray m k l S (t+1) + 1 + 1 ≤ ray m k l S t at q
    unfold bit at *
    omega
  · have v := ray_desc m k l S t
    simp [bit,lo] at eq ⊢
    omega

#print axioms emit
#print axioms flux
#print axioms still
#print axioms right_le
end PaidFlux
