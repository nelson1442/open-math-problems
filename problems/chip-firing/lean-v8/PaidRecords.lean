import PaidSlots
namespace PaidRecords
open PaidChain PaidArm PaidProfile PaidTerminal PaidGeometry PaidDeck PaidLineage PaidSlots
  PaidScan PaidBudget PaidHistory PaidUpper
open scoped Classical

/-- Remaining comparison obligations stated only at literal tail counts.
    k,t refer to prefix sizes in the original (unreflected) numbering. -/
structure Comparisons (m : Nat) (C : Track) : Prop where
  same : ∀ e f, occurs m C e → occurs m C f → e.left=f.left → time f<time e →
    ∀ k t, Record m C e k → Record m C f t → (if e.left then k≤t else t≤k)
  across : ∀ e f, occurs m C e → occurs m C f → e.left=true → f.left=false →
    ∀ k t, Record m C e k → Record m C f t → t≤k
  one : ∀ e, occurs m C e → isB0 m C e →
    ∀ k t, Record m C e k → Record m C e t → k=t

def textAt (m : Nat) (C : Track) (i k : Int) : Prop :=
  ∃ e, occurs m C e ∧ i=slot m C e ∧ ∃ t : Nat, k=t ∧ Record m C e t
def rigidAt (m : Nat) (C : Track) (i : Int) : Prop :=
  ∃ e, occurs m C e ∧ i=slot m C e ∧ isB0 m C e

noncomputable def shelf (m : Nat) (C : Track) (r : Int) : Shelf where
  marks := fun i => textAt m C (addr m C r i)
  rigid := fun i => rigidAt m C (addr m C r i)

variable {m k : Nat} {C : Track} {r j s i : Int} {e f : Point}

theorem ordered (p : Comparisons m C) (lo : 0≤r) (hi : r≤m) :
    Ordered (shelf m C r).marks := by
  intro i j k l less a b
  obtain ⟨e,w,g,t,d,h⟩ := a
  obtain ⟨f,u,y,v,n,o⟩ := b
  have eq := between lo hi C less
  rw [g,y] at eq
  rcases PaidSlots.compare w u eq with ⟨a,b⟩|⟨a,b⟩
  · have z := p.across e f w u a b t v h o; omega
  · split at b
    · next c =>
      have z := p.same f e u w a.symm b v t o h
      rw [← a,if_pos c] at z
      omega
    · next c =>
      have z := p.same e f w u a b t v h o
      rw [if_neg c] at z
      omega

theorem single (p : Comparisons m C) (r : Int) :
    Width (shelf m C r).marks (shelf m C r).rigid := by
  intro i k l u w g
  obtain ⟨e,a,b,c⟩ := u
  obtain ⟨f,r1,b1,t,k1,h1⟩ := w
  obtain ⟨z,r2,b2,d,k2,h2⟩ := g
  have f1 := unique a r1 (b.symm.trans b1)
  have z1 := unique a r2 (b.symm.trans b2)
  subst f; subst z
  have h := p.one e a c t d h1 h2
  omega

theorem rigid_iff (w : occurs m C e) (eq : addr m C r i=slot m C e) :
    (shelf m C r).rigid i ↔ isB0 m C e := by
  constructor
  · rintro ⟨f,g,y,h⟩
    have u := unique w g (eq.symm.trans y)
    subst f; exact h
  · exact fun h => ⟨e,w,eq,h⟩

theorem marked (w : occurs m C e) (eq : addr m C r i=slot m C e)
    (h : Record m C e k) : (shelf m C r).marks i k := ⟨e,w,eq,k,rfl,h⟩

theorem free (p : Chain m C) (q : Limits m C)
    (w : occurs m C e) (no : ¬isB0 m C e) (eq : addr m C r i=slot m C e) :
    Free m (ht e) (C (ht e)) (shelf m C r) (gap m e) i := by
  refine ⟨fun x => no ((rigid_iff w eq).mp x),?_⟩
  intro k h
  have t := estimate p q w h (marked w eq)
  unfold snap at t
  suffices b : 2-margin m C e k ≤ max (gap m e-ht e-k) ((k:Int)-gap m e-ht e) by
    simp [roof] <;> omega
  have d : bit (isC m C e) = if e.post then 0 else 1 := by
    unfold bit isC
    unfold isB0 at no
    cases a : e.post
    · have y : pending m C e.r e.left := by
        by_cases v : pending m C e.r e.left
        · exact v
        · exact (no ⟨a,v⟩).elim
      simp [y]
    · simp
  unfold margin
  rw [d]
  unfold rank ht gap A B
  cases e.left <;> cases e.post <;> simp <;> omega

theorem complete (p : Chain m C) (q : Limits m C)
    (w : occurs m C e) (yes : isB0 m C e) (eq : addr m C e.r (gap m e)=slot m C e) :
    Complete m e.r (C e.r) (shelf m C e.r) (gap m e) e.left := by
  refine ⟨(rigid_iff w eq).mpr yes,?_⟩
  intro k h
  have t := estimate p q w h (marked w eq)
  have d : bit (isC m C e)=0 := by simp [bit,isC,yes.2]
  have z : ht e=e.r := by simp [ht,yes.1]
  unfold snap margin at t
  rw [d,z] at t
  unfold rank at t
  simp only [edge]
  cases b : e.left <;> simp only [b,gap,A,B,Bool.false_eq_true,if_true,if_false] at t ⊢ <;> omega

theorem matched (eq : addr m C r i=addr m C s j) :
    Matches (shelf m C r) (shelf m C s) i j := by
  change textAt m C (addr m C r i) = textAt m C (addr m C s j) ∧
    (rigidAt m C (addr m C r i) ↔ rigidAt m C (addr m C s j))
  rw [eq]; exact ⟨rfl,Iff.rfl⟩

#print axioms ordered
#print axioms single
#print axioms free
#print axioms complete
end PaidRecords
