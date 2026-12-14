import PaidMass
namespace PaidClock
open PaidPhysical PaidMass

abbrev adj (i j : Int) : Prop := j=i-1 ∨ j=i+1
abbrev near (i j : Int) : Prop := i-1≤j ∧ j≤i+1
abbrev far (i j : Int) : Prop := j<i-1 ∨ i+1<j

/-- The two oriented excess bounds are a *single* directed clock rule:
    once a site is positive, either neighbour has R ≤ R_here+1. -/
structure Valid (m : Nat) (S : Conf) (R : Clock) : Prop where
  occ : ∀ i, mass (2*m+1) S i = force m R i
  lo : ∀ i, 0 ≤ R i
  hi : ∀ i, R i ≤ initial m i
  slope : ∀ i j, adj i j → R i < width m i → R j ≤ R i+1

variable {m x y : Nat} {i j : Int} {S T : Conf} {R : Clock}

theorem first (m : Nat) : Valid m (center m) (initial m) :=
  ⟨start m,fun _ => (tri_bound _).1,fun _ => Int.le_refl _,
   fun i _ _ h => ((show ¬initial m i < width m i from
      Int.not_lt.mpr (tri_bound _).2) h).elim⟩

theorem lip {m : Nat} {i j : Int} (u : near i j) :
    width m i - 1 ≤ width m j ∧ width m j ≤ width m i+1 := by
  unfold near at u
  unfold width
  omega

theorem Valid.boundary (v : Valid m S R) (d : width m i ≤ 0) : R i=0 := by
  have lo := v.lo i
  have hi := v.hi i
  unfold initial at hi
  rw [tri_base _ d] at hi
  omega

theorem Valid.needed (v : Valid m S R) (u : Legal (2*m+1) i S T x y) :
    0 < R i ∧ 0 < width m i := by
  have a := has_pair u
  rw [v.occ] at a
  unfold force stable at a
  have l := v.lo (i-1)
  have r := v.lo (i+1)
  have h : 0<R i := by omega
  refine ⟨h,?_⟩
  by_cases e : width m i≤0
  · have b := v.boundary e; omega
  · omega

theorem Valid.neighborLow (v : Valid m S R) (p : R i ≤ width m i) (w : adj i j) :
    R i-1≤R j := by
  by_cases e : R j < width m j
  · have z := v.slope j i (by unfold adj at *; omega) e; omega
  · have l := lip (m:=m) (i:=i) (j:=j) (by unfold near; unfold adj at w; omega)
    omega

/-- The layer test is made *before* firing; the two neighbours each
    have r or r-1 remaining, at least one r-1, and the pile has size 2 or 3. -/
theorem Valid.positive (v : Valid m S R) (u : Legal (2*m+1) i S T x y)
    (p : R i ≤ width m i) :
    (∀ j, adj i j → R j=R i ∨ R j=R i-1) ∧
    (R (i-1)=R i-1 ∨ R (i+1)=R i-1) ∧
    (mass (2*m+1) S i=2 ∨ mass (2*m+1) S i=3) := by
  have a := has_pair u
  have b := v.occ i
  unfold force stable at b
  have l := v.neighborLow p (Or.inl rfl : adj i (i-1))
  have r := v.neighborLow p (Or.inr rfl : adj i (i+1))
  refine ⟨?_,by omega,by omega⟩
  intro j e
  rcases e with q|q <;> rw [q] <;> omega

theorem Valid.step (v : Valid m S R) (u : Legal (2*m+1) i S T x y) :
    Valid m T (drop R i) := by
  constructor
  · intro j; rw [fired u,force_drop,v.occ]
  · intro j
    unfold drop; split
    · subst j; have t := (v.needed u).1; omega
    · have t := v.lo j; omega
  · intro j; have t := v.hi j; unfold drop; omega
  · intro a b e p
    by_cases t : a=i
    · subst a
      have w : R i≤width m i := by unfold drop at p; omega
      have z := (v.positive u w).1 b e
      unfold drop; omega
    · have z := v.slope a b e (by unfold drop at p; omega)
      unfold drop; omega

def Halted (n : Nat) (S : Conf) : Prop := ∀ i, mass n S i ≤ 1

theorem Valid.convex (v : Valid m S R) (h : Halted (2*m+1) S)
    (a : 0≤i) (b : i≤2*(m:Int)) : 2*R i ≤ R (i-1)+R (i+1) := by
  have t := h i
  rw [v.occ] at t
  unfold force stable at t
  rw [if_pos ⟨a,b⟩] at t
  omega

theorem Valid.rises (v : Valid m S R) (h : Halted (2*m+1) S)
    (a : 0≤i) (b : i≤2*(m:Int)) : R (i-1)≤R i := by
  generalize e : i.toNat = t
  induction t generalizing i with
  | zero =>
    have r := v.boundary (i:=i-1) (by unfold width; omega)
    have l := v.lo i
    omega
  | succ t ih =>
    have u := ih (i:=i-1) (by omega) (by omega) (by omega)
    have c := v.convex h (i:=i-1) (by omega) (by omega)
    rw [show i-1+1=i by omega] at c
    omega

/-- No abelianity assumption: triangular counts are forced by the local
    mass balance and termination. -/
theorem Valid.done (v : Valid m S R) (h : Halted (2*m+1) S) (i : Int) : R i = 0 := by
  by_cases z : width m i≤0
  · exact v.boundary z
  have l : 0≤i := by unfold width at z; omega
  have r : i≤2*(m:Int) := by unfold width at z; omega
  clear z
  generalize e : (2*(m:Int)-i).toNat = t
  induction t generalizing i with
  | zero => exact v.boundary (by unfold width; omega)
  | succ t ih =>
    have u := ih (i:=i+1) (by omega) (by omega) (by omega)
    have a := v.rises h (i:=i+1) (by omega) (by omega)
    rw [show i+1-1=i by omega] at a
    have b := v.lo i
    omega

#print axioms first
#print axioms Valid.positive
#print axioms Valid.step
#print axioms Valid.done
end PaidClock
