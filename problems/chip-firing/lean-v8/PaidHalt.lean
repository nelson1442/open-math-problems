import PaidTheorem
namespace PaidHalt
open PaidTerminal PaidPhysical PaidSwitch PaidNormalize PaidConflict PaidClock PaidMass
open scoped Classical

theorem rearrangement {a b : List Nat} (v : a.Nodup)
    (t : ∀ i, i∈a → i∈b) (n : a.length=b.length) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero (by simpa using n.symm : b.length=0)]
  | cons i a ih =>
    obtain ⟨x,y⟩ := List.nodup_cons.mp v
    have s := t i (by simp)
    have z := List.perm_cons_erase s
    refine (List.Perm.cons i (ih (b:=b.erase i) y ?_ ?_)).trans z.symm
    · intro j r
      have ne : j≠i := by intro h;subst j;contradiction
      exact (List.mem_erase_of_ne ne).mpr (t j (by simp [r]))
    rw [List.length_erase_of_mem s];simp only [List.length_cons] at n;omega

theorem occupied {T : Conf} {n : Nat} (a : ∀ i : Nat, i<n → 0<mass n T i) :
    ∃ π : Nat → Nat, IsPermutation π n ∧ ∀ i, i<n → T (π i)=i := by
  have w : ∀ i : Nat, ∃ j, i<n → j<n ∧ T j=i := by
    intro i
    by_cases s : i<n
    · obtain ⟨j,b,u⟩ := present (a i s)
      exact ⟨j,fun _ => ⟨b,u⟩⟩
    exact ⟨0,fun x => (s x).elim⟩
  let π (i : Nat) := Classical.choose (w i)
  have f (i : Nat) (b : i<n) : π i<n ∧ T (π i)=i := Classical.choose_spec (w i) b
  refine ⟨π,?_,fun i b => (f i b).2⟩
  apply rearrangement _ _ (List.length_map π)
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j x y g
    change π i≠π j
    intro e
    have l := (f i (List.mem_range.mp x)).2
    have r := (f j (List.mem_range.mp y)).2
    rw [e] at l;omega
  intro j e
  obtain ⟨i,b,rfl⟩ := List.mem_map.mp e
  exact List.mem_range.mpr (f i (List.mem_range.mp b)).1

theorem endpoint {m : Nat} {T : Conf} {shots : List Shot} (u : Path m T shots)
    (h : Halted (2*m+1) T) :
    ∃ π : Nat → Nat, IsPermutation π (2*m+1) ∧ ∀ i, i<2*m+1 → T (π i)=i := by
  obtain ⟨_,q,_,_⟩ := normal_halt u h
  apply occupied;intro i b
  rw [q.valid.occ]
  simp [force,stable,show (i:Int)≤2*m by omega]

/-- The ordered pair (a,b) contributes exactly once if b<a and label
    a finishes strictly to the left of label b. -/
def disorder (n : Nat) (T : Conf) :=
  total n (fun a => total n (fun b => if b<a ∧ T a<T b then 1 else 0))

theorem identify {n : Nat} {T : Conf} {π : Nat → Nat}
    (p : IsPermutation π n) (s : ∀ i, i<n → T (π i)=i) :
    disorder n T=inversions π n := by
  unfold disorder inversions
  rw [reindex p]
  apply PaidTerminal.ext
  intro i x
  rw [reindex p]
  unfold downs
  apply PaidTerminal.ext
  intro j y
  rw [s i x,s j y]
  simp [and_comm]

/-- No permutation, support, chronology or choice-of-move assumption. -/
theorem odd {m : Nat} {T : Conf} {shots : List Shot} (u : Path m T shots)
    (h : Halted (2*m+1) T) : disorder (2*m+1) T ≤ m := by
  obtain ⟨π,p,s⟩ := endpoint u h
  rw [identify p s]
  exact PaidTheorem.odd_inversions u p s

#print axioms endpoint
#print axioms identify
#print axioms odd
end PaidHalt
