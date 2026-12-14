import PaidUpper
import PaidGapTransfers
namespace PaidPhysical
open PaidTerminal PaidGapTransfers PaidProfile

/-- Label i is in 0,...,n-1. Sites are translated so that zero is m. -/
abbrev Conf := Nat → Int

def wt (k x : Nat) : Int := delta (decide (x < k))

def cost (S : Conf) (j : Int) (k x : Nat) : Int :=
  if S x < j then wt k x else 0

/-- The k labels in the rank prefix contribute k before the spatial
    prefix is read. Each entry then toggles its discrepancy by ±1. -/
def val (n k : Nat) (S : Conf) (j : Int) : Int :=
  k + total n (cost S j k)
def prof (n k : Nat) (S : Conf) (h : Int) : Profile :=
  fun j => val n k S j - h

def spike (x : Nat) (c : Int) (y : Nat) : Int := if y=x then c else 0

theorem one (n x : Nat) (c : Int) :
    total n (spike x c) = if x<n then c else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,spike]
    split <;> split <;> split <;> omega

structure Legal (n : Nat) (j : Int) (S T : Conf) (x y : Nat) : Prop where
  lt : x<y
  bound : y<n
  l : S x=j
  r : S y=j
  move : ∀ z, z<n → T z = if z=x then j-1 else if z=y then j+1 else S z

def Empty (n : Nat) (S : Conf) (j : Int) : Prop :=
  ∀ z, z<n → S z≠j

def Pair (n : Nat) (j : Int) (S T : Conf) : Prop :=
  ∃ x y, Legal n j S T x y ∧ ∀ z, z<n → S z=j → z=x ∨ z=y

def Triple (n : Nat) (j s : Int) (S T : Conf) : Prop :=
  ∃ x y z : Nat, x<y ∧ y<z ∧ z<n ∧ S x=j ∧ S y=j ∧ S z=j ∧
    (∀ w, w<n → S w=j → w=x ∨ w=y ∨ w=z) ∧
    Legal n j S T (if s<0 then y else x) (if 0<s then y else z)

variable {n k x y : Nat} {j i h s : Int} {S T : Conf}

theorem Legal.same (u : Legal n j S T x y) (hi : i<j ∨ j+1<i) :
    val n k T i = val n k S i := by
  unfold val
  apply congrArg (fun v : Int => k + v)
  apply PaidTerminal.ext
  intro z hz
  unfold cost
  rw [u.move z hz]
  by_cases a : z=x
  · subst z; rw [u.l]; split <;> split <;> omega
  by_cases b : z=y
  · subst z; rw [u.r]; split <;> split <;> omega
  rw [if_neg a,if_neg b]

theorem Empty.flat (u : Empty n S j) :
    val n k S (j+1) = val n k S j := by
  unfold val
  apply congrArg (fun v : Int => k + v)
  apply PaidTerminal.ext
  intro z hz
  have t := u z hz
  unfold cost
  simp only [show S z < j+1 ↔ S z < j by omega]

theorem Legal.transfer (u : Legal n j S T x y) :
    val n k T j = val n k S j + wt k x ∧
    val n k T (j+1) = val n k S (j+1) - wt k y := by
  have hx : x<n := Nat.lt_trans u.lt u.bound
  have hy := u.bound
  have lt := u.lt
  have a : total n (cost T j k) = total n (fun w => cost S j k w + spike x (wt k x) w) := by
    apply PaidTerminal.ext
    intro z hz
    simp only [cost,spike,u.move z hz]
    by_cases p : z=x
    · subst z; simp [u.l] <;> omega
    by_cases q : z=y
    · subst z; simp [p,u.r] <;> omega
    · simp [p,q]
  have b : total n (cost T (j+1) k) =
      total n (fun w => cost S (j+1) k w - spike y (wt k y) w) := by
    apply PaidTerminal.ext
    intro z hz
    simp only [cost,spike,u.move z hz]
    by_cases p : z=x
    · subst z; simp [u.l,show x≠y by omega,show j-1<j+1 by omega] <;> omega
    by_cases q : z=y
    · subst z; simp [p,u.r] <;> omega
    · simp [p,q]
  rw [plus,one,if_pos hx] at a
  rw [minus,one,if_pos hy] at b
  unfold val
  omega

theorem gap (S : Conf) (j : Int) (k z : Nat) :
    cost S (j+1) k z = cost S j k z + (if S z=j then wt k z else 0) := by
  unfold cost
  split <;> split <;> split <;> omega

theorem Pair.empty (u : Pair n j S T) : Empty n T j := by
  obtain ⟨x,y,F,C⟩ := u
  intro z hz
  rw [F.move z hz]
  split
  · omega
  split
  · omega
  intro eq
  rcases C z hz eq with a | a <;> contradiction

theorem Pair.same (u : Pair n j S T) (hi : i<j ∨ j+1<i) :
    val n k T i = val n k S i := by
  obtain ⟨_,_,F,_⟩ := u
  exact F.same hi

theorem Triple.same (u : Triple n j s S T) (hi : i<j ∨ j+1<i) :
    val n k T i = val n k S i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,F⟩ := u
  exact F.same hi

theorem Pair.exact (u : Pair n j S T) :
    val n k T j = max (val n k S j) (val n k S (j+1)) - 1 ∧
    val n k T (j+1) = val n k T j := by
  have emp := u.empty
  obtain ⟨x,y,F,C⟩ := u
  have lt := F.lt
  have hy := F.bound
  have a : total n (cost S (j+1) k) =
      total n (fun w => (cost S j k w + spike x (wt k x) w) + spike y (wt k y) w) := by
    apply PaidTerminal.ext
    intro z hz
    rw [gap]
    by_cases p : z=x
    · subst z; simp [F.l,spike,show x≠y by omega]
    by_cases q : z=y
    · subst z; simp [F.r,spike,p]
    · have ne : S z≠j := fun h => q ((C z hz h).resolve_left p)
      simp [ne,spike,p,q]
  rw [plus,plus,one,one,if_pos hy,if_pos (show x<n by omega)] at a
  have hx : decide (y<k)=true → decide (x<k)=true := by simp; omega
  have t : val n k S (j+1) = val n k S j + wt k x + wt k y := by
    unfold val; omega
  rw [(F.transfer (k:=k)).1] at *
  exact ⟨forcedPair _ _ _ _ hx t,by simpa [(F.transfer (k:=k)).1] using (emp.flat (k:=k))⟩

theorem Triple.exact (u : Triple n j s S T) :
    val n k T j ≤ max (val n k S j - 1)
      (if s<0 then val n k S (j+1) else val n k S (j+1) - 2) ∧
    val n k T (j+1) ≤ max (val n k S (j+1) - 1)
      (if 0<s then val n k S j else val n k S j - 2) := by
  obtain ⟨x,y,z,xy,yz,hz,hx,hy,hs,C,F⟩ := u
  have a : total n (cost S (j+1) k) =
      total n (fun w => ((cost S j k w + spike x (wt k x) w) +
        spike y (wt k y) w) + spike z (wt k z) w) := by
    apply PaidTerminal.ext
    intro w hw
    rw [gap]
    by_cases p : w=x
    · subst w; simp [hx,spike,show x≠y by omega,show x≠z by omega]
    by_cases q : w=y
    · subst w; simp [hy,spike,p,show y≠z by omega]
    by_cases t : w=z
    · subst w; simp [hs,spike,p,q]
    · have ne : S w≠j := fun h => t (((C w hw h).resolve_left p).resolve_left q)
      simp [ne,spike,p,q,t]
  rw [plus,plus,plus,one,one,one,if_pos hz,
      if_pos (show x<n by omega),if_pos (show y<n by omega)] at a
  have m : decide (y<k)=true → decide (x<k)=true := by simp; omega
  have r : decide (z<k)=true → decide (y<k)=true := by simp; omega
  have t : val n k S (j+1) = val n k S j + wt k x + wt k y + wt k z := by
    unfold val; omega
  obtain ⟨l1,l2⟩ := F.transfer (k:=k)
  rw [l1,l2]
  by_cases neg : s<0
  · simp only [if_pos neg,if_neg (show ¬0<s by omega)]
    obtain ⟨a,b⟩ := retainMin _ _ _ _ _ m r t
    exact ⟨a,by unfold wt; omega⟩
  by_cases pos : 0<s
  · simp only [if_neg neg,if_pos pos]
    obtain ⟨a,b⟩ := retainMax _ _ _ _ _ m r t
    exact ⟨by unfold wt; omega,b⟩
  · simp only [if_neg neg,if_neg pos]
    obtain ⟨a,b⟩ := extremalTriple _ _ _ _ _ m r t
    exact ⟨by unfold wt; omega,by unfold wt; omega⟩


def listTotal (f : Nat → Int) : List Nat → Int
  | [] => 0
  | a :: l => f a + listTotal f l

theorem permTotal {a b : List Nat} (h : a.Perm b) (f : Nat → Int) :
    listTotal f a = listTotal f b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [listTotal,ih]
  | swap => simp only [listTotal]; omega
  | trans _ _ ih jh => exact Eq.trans ih jh

theorem totalAppend (l : List Nat) (x : Nat) (f : Nat → Int) :
    listTotal f (l ++ [x]) = listTotal f l + f x := by
  induction l with
  | nil => simp [listTotal]
  | cons h t ih => simp only [List.cons_append,listTotal,ih]; omega

theorem byRange (n : Nat) (f : Nat → Int) (π : Nat → Nat) :
    listTotal f ((List.range n).map π) = total n (fun i => f (π i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,totalAppend,ih,total]

theorem reindex {π : Nat → Nat} (perm : IsPermutation π n) (f : Nat → Int) :
    total n f = total n (fun i => f (π i)) := by
  have a := permTotal perm f
  rw [byRange] at a
  have e := byRange n f id
  rw [List.map_id] at e
  exact e.symm.trans a.symm

theorem prefixSum (π : Nat → Nat) (n j k : Nat) :
    total n (fun i => if i<j then wt k (π i) else 0) =
      (min n j : Nat) - 2*count π (min n j) k := by
  induction n with
  | zero => simp [count,total]
  | succ n ih =>
    rw [total,ih]
    by_cases u : n < j
    · rw [if_pos u, Nat.min_eq_left (by omega : n+1 ≤ j),
          Nat.min_eq_left (by omega : n ≤ j),step]
      by_cases eq : π n < k <;> simp [wt,delta,eq] <;> omega
    · rw [if_neg u,Nat.min_eq_right (by omega : j ≤ n+1),
          Nat.min_eq_right (by omega : j ≤ n)]
      omega

/-- A permutation of labels on successive sites has the endpoint
    disagreement profile used in the independent inversion count. -/
theorem finish {π : Nat → Nat} (perm : IsPermutation π n)
    (settled : ∀ i, i<n → T (π i)=i) (j : Nat) (hj : j≤n) :
    prof n k T 0 j = phi π j k := by
  have e : total n (cost T j k) = total n (fun i => if i<j then wt k (π i) else 0) := by
    rw [reindex perm]
    apply PaidTerminal.ext
    intro i hi
    simp [cost,settled i hi]
  rw [prefixSum,Nat.min_eq_right hj] at e
  unfold prof val phi
  rw [e]
  omega

#print axioms finish
#print axioms Legal.transfer
#print axioms Pair.exact
#print axioms Triple.exact
end PaidPhysical
