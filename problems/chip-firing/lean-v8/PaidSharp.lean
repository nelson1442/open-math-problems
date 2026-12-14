import PaidPeak
namespace PaidSharp
open PaidTerminal PaidPhysical PaidSwitch PaidNormalize PaidClock PaidMass PaidHalt PaidStack PaidPeak
open PaidRays PaidEnvelope

variable {m n : Nat} {S T : Conf} {R : Clock} {shots : List Shot}

theorem mobile (v : Valid m S R) (a : S (2*m)=m) (h : ¬Halted (2*m+1) S) :
    ∃ j T x y, Legal (2*m+1) j S T x y ∧ y<2*m ∧ T (2*m)=m := by
  have w : ¬Separated (2*m) S := fun b => h (frozen_halts v a (separated b))
  apply Classical.byContradiction; intro z
  apply w;intro x y d b eq
  let T : Conf := fun i => if i=x then S x-1 else if i=y then S x+1 else S i
  have u : Legal (2*m+1) (S x) S T x y := ⟨d,by omega,rfl,eq.symm,fun _ _=>rfl⟩
  exact z ⟨_,T,x,y,u,b,by unfold T;rw [if_neg (by omega),if_neg (by omega),a]⟩

theorem finish (u : Path m S shots) (v : Valid m S R) (a : S (2*m)=m) :
    ∃ T es, Path m T es ∧ Halted (2*m+1) T ∧ T (2*m)=m := by
  generalize e : (potential m R).toNat=t
  induction t using Nat.strongRecOn generalizing S R shots with
  | ind t ih =>
    by_cases h : Halted (2*m+1) S
    · exact ⟨S,shots,u,h,a⟩
    obtain ⟨j,T,x,y,g,_,c⟩ := mobile v a h
    have z := v.step g
    have w := count_move v g
    have b := count_nonneg z
    exact ih _ (by omega : (potential m (drop R j)).toNat<t)
      (.next ⟨j,x,y⟩ u g) z c rfl

theorem realize (m : Nat) :
    ∃ T es, Path m T es ∧ Halted (2*m+1) T ∧ T (2*m)=m :=
  finish .start (PaidClock.first m) rfl

theorem right (u : Path m T shots) (h : Halted (2*m+1) T) :
    full m false T 1=m := by
  by_cases hm : 0<m
  · obtain ⟨_,q,_,_⟩ := normal_halt u h
    rw [full_count q false (by omega) (by omega)];omega
  have z : m=0 := by omega
  subst m
  obtain ⟨π,p,v⟩ := endpoint u h
  unfold full
  rw [reindex p]
  have e := v 0 (by decide)
  simp [total,along,e]

theorem enough (h : T (2*m)=m) :
    full m false T 1 ≤ disorder (2*m+1) T := by
  unfold disorder
  rw [total]
  rw [←Int.zero_add (full m false T 1)]
  apply Int.add_le_add
  · refine Int.le_trans (b:=total (2*m) (fun _=>0)) (by rw [allZero];omega) ?_
    apply sum_mono
    intro i _
    refine Int.le_trans (b:=total (2*m+1) (fun _=>0)) (by rw [allZero];omega) ?_
    apply sum_mono
    intro j _;split <;>omega
  unfold full
  apply sum_mono;intro i b
  by_cases z : i=2*m
  · subst i;simp [along,h]
  simp only [along,Bool.false_eq_true,if_false,h]
  split <;>split <;>omega

theorem attain (m : Nat) : ∃ S, Reachable (2*m+1) S ∧
    Separated (2*m+1) S ∧ disorder (2*m+1) S=m := by
  obtain ⟨T,_,p,h,a⟩ := realize m
  have y := right p h
  have c := enough a
  have w := PaidHalt.odd p h
  exact ⟨_,back p,translate_sep (no_pair h) _,by rw [translate_count];omega⟩

/-- Every positive odd size: the maximum inversion count is exactly m. -/
theorem exact_maximum (m : Nat) :
    (∀ S, Reachable (2*m+1) S → Separated (2*m+1) S → disorder (2*m+1) S ≤ m) ∧
    (∃ S, Reachable (2*m+1) S ∧ Separated (2*m+1) S ∧ disorder (2*m+1) S=m) :=
  ⟨fun _ p h => PaidStack.upper p h,attain m⟩

#print axioms mobile
#print axioms realize
#print axioms enough
#print axioms attain
#print axioms exact_maximum
end PaidSharp
