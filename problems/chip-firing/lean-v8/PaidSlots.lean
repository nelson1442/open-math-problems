import PaidArm
namespace PaidSlots
open PaidChain PaidArm PaidProfile PaidTerminal PaidGeometry PaidDeck PaidLineage
open scoped Classical

/-- A complete side uses one record in its layer. A pending side uses
    two, one at entry and the other after its final core firing. The
    initial two central records are read only on exit from layer zero. -/
noncomputable def extra (m : Nat) (C : Track) (l : Bool) (r : Int) :=
  bit (r<m ∧ pending m C r l)

noncomputable def off (m : Nat) (C : Track) (l : Bool) (r : Int) :=
  total r.toNat (fun i => extra m C l (i+1:Nat))

noncomputable def height (m : Nat) (C : Track) (e : Point) :=
  e.r + off m C e.left e.r - bit (e.post=true ∧ e.r<m)
noncomputable def slot (m : Nat) (C : Track) (e : Point) :=
  if e.left then height m C e - 2*m - 1 else 2*(m:Int)+1 - height m C e
noncomputable def addr (m : Nat) (C : Track) (r j : Int) :=
  if j≤m then j + off m C true r - 2*m - 1 else j - off m C false r

/-- Larger clock means earlier time on an arm. -/
def time (e : Point) : Int := 2*e.r + if e.post then 0 else 1

variable {m : Nat} {C : Track} {l : Bool} {r s i j : Int} {e f : Point}

theorem advance (m : Nat) (C : Track) (l : Bool) (u : 0<r) :
    off m C l r=off m C l (r-1)+extra m C l r := by
  unfold off
  rw [show r.toNat=(r-1).toNat+1 by omega,total]
  rw [show (((r-1).toNat+1:Nat):Int)=r by omega]

theorem range (m : Nat) (C : Track) (l : Bool) (u : 0≤r) :
    0≤off m C l r ∧ off m C l r≤r := by
  suffices a : ∀ k : Nat, 0≤off m C l k ∧ off m C l k≤k by
    have b := a r.toNat
    rw [show (r.toNat:Int)=r by omega] at b
    exact b
  intro k
  induction k with
  | zero => simp [off,total]
  | succ k ih =>
    rw [advance m C l (r:=((k+1:Nat):Int)) (by omega),show ((k+1:Nat):Int)-1=k by omega]
    unfold extra bit
    omega

theorem mono (m : Nat) (C : Track) (l : Bool) (u : 0≤s) (v : s≤r) :
    off m C l s ≤ off m C l r := by
  suffices a : ∀ k : Nat, s≤k → off m C l s≤off m C l k by
    have b := a r.toNat (by omega)
    rw [show (r.toNat:Int)=r by omega] at b
    exact b
  intro k
  induction k with
  | zero =>
    intro h
    rw [show s=((0:Nat):Int) by omega]
    omega
  | succ k ih =>
    intro h
    by_cases e : s=((k+1:Nat):Int)
    · rw [e]; omega
    have a := ih (by omega)
    rw [advance m C l (r:=((k+1:Nat):Int)) (by omega),show ((k+1:Nat):Int)-1=k by omega]
    unfold extra bit
    omega

theorem bounds (u : occurs m C e) :
    e.r+off m C e.left (e.r-1)≤height m C e ∧
    height m C e≤e.r+off m C e.left e.r ∧ height m C e≤2*(m:Int) := by
  obtain ⟨a,h,t⟩ := u
  have b := advance m C e.left a
  have c := range m C e.left (r:=e.r) (by omega)
  have e1 : bit (e.post=true ∧ e.r<m) ≤ extra m C e.left e.r := by
    unfold extra bit
    split
    · next y =>
      rw [if_pos y.1] at t
      have g : pending m C e.r e.left := t.resolve_left (by omega)
      rw [if_pos (And.intro y.2 g)]; omega
    · omega
  have e2 : 0≤bit (e.post=true ∧ e.r<m) := by unfold bit; omega
  unfold height; omega

theorem earlier (u : occurs m C e) (w : occurs m C f)
    (same : e.left=f.left) (q : time f<time e) :
    height m C f < height m C e := by
  have a := u.1
  have b := w.1
  unfold time at q
  by_cases eq : e.r=f.r
  · obtain ⟨_,_,t⟩ := u
    have ef : e.post=false ∧ f.post=true := by
      cases h : e.post <;> cases i : f.post <;> simp [h,i,eq] at q ⊢ <;> omega
    have sz : e.r<m := by simpa [ef.1] using t
    have sy : f.r<m := by omega
    unfold height bit
    simp only [ef.1,ef.2,sz,sy,Bool.false_eq_true,false_and,and_self,if_false,if_true]
    rw [eq,same]; omega
  have low := (bounds u).1
  have high := (bounds w).2.1
  have lt := mono m C f.left (s:=f.r) (r:=e.r-1) (by omega) (by omega)
  rw [same] at low
  omega

theorem sign (u : occurs m C e) :
    (e.left=true ∧ slot m C e<0) ∨ (e.left=false ∧ 0<slot m C e) := by
  have x := (bounds u).2.2
  unfold slot
  cases e.left <;> simp <;> omega

theorem same_time (s : e.left=f.left) (q : time e=time f) : e=f := by
  cases e with
  | mk r l p =>
    cases f with
    | mk t b a =>
      simp only at s
      subst b
      cases p <;> cases a <;> simp [time] at q ⊢ <;> omega

theorem same_arm (u : occurs m C e) (w : occurs m C f) (eq : slot m C e=slot m C f) :
    e.left=f.left := by
  rcases sign u with ⟨l,h⟩|⟨l,h⟩ <;> rcases sign w with ⟨r,t⟩|⟨r,t⟩
  all_goals first | exact l.trans r.symm | omega

theorem compare (u : occurs m C e) (w : occurs m C f) (lt : slot m C e<slot m C f) :
    (e.left=true ∧ f.left=false) ∨ (e.left=f.left ∧
      (if e.left then time e<time f else time f<time e)) := by
  have x := sign u
  have y := sign w
  by_cases same : e.left=f.left
  · refine Or.inr ⟨same,?_⟩
    by_cases eq : time e=time f
    · have g : e=f := same_time same eq
      subst f; omega
    unfold slot at lt
    rw [← same] at lt
    rcases (show time f<time e ∨ time e<time f by omega) with a|a
    · have h := earlier u w same a
      cases v : e.left <;> simp [v] at lt ⊢ <;> omega
    · have h := earlier w u same.symm a
      cases v : e.left <;> simp [v] at lt ⊢ <;> omega
  · left
    rcases x with ⟨l,h⟩|⟨l,h⟩ <;> rcases y with ⟨r,t⟩|⟨r,t⟩
    all_goals first | exact ⟨l,r⟩ | exact (same (l.trans r.symm)).elim | omega

theorem unique (u : occurs m C e) (w : occurs m C f) (eq : slot m C e=slot m C f) :
    e=f := by
  have same := same_arm u w eq
  have qt : time e=time f := by
    unfold slot at eq
    rw [← same] at eq
    have tie : height m C e=height m C f := by
      cases v : e.left <;> simp [v] at eq <;> omega
    by_cases a : time f<time e
    · have h := earlier u w same a; omega
    by_cases b : time e<time f
    · have h := earlier w u same.symm b; omega
    omega
  exact same_time same qt

theorem between (u : 0≤r) (v : r≤m) (C : Track) (ij : i<j) :
    addr m C r i < addr m C r j := by
  have x := range m C true u
  have y := range m C false u
  unfold addr
  omega

#print axioms bounds
#print axioms compare
#print axioms unique
end PaidSlots
