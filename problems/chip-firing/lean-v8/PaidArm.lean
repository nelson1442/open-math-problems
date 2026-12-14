import PaidChain
namespace PaidArm
open PaidChain PaidMass PaidClock PaidGeometry PaidSlice PaidPhysical PaidTerminal PaidSwitch
  PaidProfile PaidDeck
open scoped Classical

def outward (left : Bool) (S : Conf) (j : Int) (k x : Nat) : Int :=
  if left then (if S x < j ∧ k≤x then 1 else 0)
  else (if j ≤ S x ∧ x<k then 1 else 0)

def population (n k : Nat) (S : Conf) (j : Int) (left : Bool) : Int :=
  total n (outward left S j k)

def rank (n k : Nat) (left : Bool) : Int := if left then (n:Int)-k else k
def inside (n : Nat) (z : Int) (left : Bool) : Int := if left then (n:Int)-z else z

theorem discrepancy (n k : Nat) (S : Conf) (j : Int) (left : Bool) :
    val n k S j = (if left then ((count id n k) - val n 0 S j)
                  else val n 0 S j - count id n k) +
                    (k:Int)-count id n k+2*population n k S j left := by
  unfold val population
  induction n with
  | zero => simp [total,count]
  | succ n ih =>
    rw [step,total,total,total]
    unfold cost wt PaidGapTransfers.delta outward at ih ⊢
    simp only [id,decide_eq_true_eq] at ih ⊢
    cases left <;> simp only [Bool.false_eq_true,if_false,if_true] at ih ⊢ <;> omega

theorem exact_count (n k : Nat) (S : Conf) (j : Int) (left : Bool) (h : k≤n) :
    val n k S j = inside n (val n 0 S j) left - rank n k left + 2*population n k S j left := by
  rw [discrepancy n k S j left,diagonal]
  unfold inside rank
  cases left <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

/-- A boundary at layer height r has radius x=m-r+1. The first two
    central gaps are read after r=m. Other layers import both sides at
    entry and an additional gap only on a pending side at exit. -/
structure Point where
  r : Int
  left : Bool
  post : Bool
deriving DecidableEq

def gap (m : Nat) (e : Point) := if e.left then A e.r else B m e.r
def exterior (m : Nat) (r : Int) (l : Bool) := if l then A r-1 else B m r
def pending (m : Nat) (C : Track) (r : Int) (l : Bool) : Prop :=
  (C r).rem (exterior m r l)=r
def occurs (m : Nat) (C : Track) (e : Point) : Prop :=
  0<e.r ∧ e.r≤m ∧ (if e.post then e.r=m ∨ pending m C e.r e.left else e.r<m)
def ht (e : Point) : Int := if e.post then e.r-1 else e.r
def snap (C : Track) (e : Point) := (C (ht e)).pos
def isC (m : Nat) (C : Track) (e : Point) : Prop :=
  e.post=false ∧ pending m C e.r e.left
def isB0 (m : Nat) (C : Track) (e : Point) : Prop :=
  e.post=false ∧ ¬pending m C e.r e.left
def amount (m : Nat) (C : Track) (e : Point) (k : Nat) :=
  population (2*m+1) k (snap C e) (gap m e) e.left
noncomputable def margin (m : Nat) (C : Track) (e : Point) (k : Nat) : Int :=
  rank (2*m+1) k e.left - 2*((m:Int)-e.r+1) + 2 + bit (isC m C e)
def Record (m : Nat) (C : Track) (e : Point) (k : Nat) : Prop :=
  k≤2*m+1 ∧ 0<amount m C e k ∧ 2*amount m C e k = margin m C e k

/-- These are population inequalities; no mark sets or sortedness
    conditions occur here. On non-C inputs the cap is floor(v/2)-x+1;
    on C inputs it increases by one at odd v only. -/
def Limits (m : Nat) (C : Track) : Prop :=
  ∀ e, occurs m C e → ∀ k : Nat, k≤2*m+1 →
      2*amount m C e k ≤ max 0 (margin m C e k)

variable {m : Nat} {C : Track} {e : Point} {k : Nat} {r : Int}

theorem raw (p : Chain m C) (u : occurs m C e) (h : k≤2*m+1) :
    prof (2*m+1) k (snap C e) (ht e) (gap m e) =
      2-margin m C e k+2*amount m C e k := by
  obtain ⟨z,s,_⟩ := u
  obtain ⟨x,v⟩ := p.step e.r z s
  have l : 0<gap m e := by unfold gap A B; omega
  have h' : gap m e≤2*(m:Int) := by unfold gap A B; omega
  have c := p.cut (r:=ht e) (by unfold ht; omega) (by unfold ht; omega)
  have t := prefix_size c.schedule l h'
  unfold prof margin amount snap
  rw [exact_count _ _ _ _ e.left h,t]
  obtain ⟨l',b'⟩ := edges m e.r s
  obtain ⟨_,_,_,L,R⟩ := v.window s
  have la : e.r≤width m (A e.r) := by unfold width A; omega
  have lb : e.r≤width m (B m e.r-1) := by unfold width B; omega
  have a := Cut.ready v.enter la
  have b := Cut.ready v.enter lb
  have d := Cut.ready v.exit (i:=A e.r) (by omega)
  have g := Cut.ready v.exit (i:=B m e.r-1) (by omega)
  have i := Cut.ready v.exit (i:=A e.r-1) (by omega)
  have j := Cut.ready v.exit (i:=B m e.r) (by omega)
  unfold inside gap ht bit isC pending exterior
  cases pl : e.left <;> cases po : e.post <;>
    simp only [pl,po,Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,false_and,true_and]
  all_goals unfold A B at *; omega

theorem estimate (p : Chain m C) (q : Limits m C) (u : occurs m C e)
    (h : k≤2*m+1) {M : Prop} (allow : Record m C e k → M) :
    prof (2*m+1) k (snap C e) (ht e) (gap m e) ≤
    max (2-margin m C e k) (1+bit M) := by
  rw [raw p u h]
  have a := q _ u _ h
  by_cases z : Record m C e k
  · have b := allow z
    rw [bit,if_pos b]
    omega
  · unfold Record at z
    unfold bit
    omega

#print axioms exact_count
#print axioms raw
#print axioms estimate
end PaidArm
