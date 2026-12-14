import PaidPass
namespace PaidHistory
open PaidTerminal PaidBudget PaidProfile PaidScan PaidWave PaidUpper PaidPhysical PaidPass

/-- The assigned core shots after a wave can occur at many sites. It
    suffices that no shot changes a gap in the certified subinterval.
    In a pending wave we exclude the rewritten boundary from this interval. -/
inductive Remote (n : Nat) (a b : Int) (S : Conf) : Conf → Prop
  | empty : Remote n a b S S
  | next {X T j x y} : Remote n a b S X → Legal n j X T x y →
      (j+1<a ∨ b<j) → Remote n a b S T

variable {n k : Nat} {a b i s h j : Int} {S X Y Z T : Conf} {f g : Frame}

theorem Remote.preserve (p : Remote n a b S T) (l : a≤j) (r : j≤b) :
    val n k T j = val n k S j := by
  induction p with
  | empty => rfl
  | next _ u o ih => rw [u.same (by omega)]; exact ih

theorem join_of_triple (q : Triple n i s Y Z)
    (after : Remote n (f.a-1) (f.b+1) Z T) (l : f.a-1≤i) (r : i≤f.b)
    (lo : front (prof n k S (h+1)) (prof n k T h) (f.a-1) i = val n k Y i-h)
    (hi : back (prof n k S (h+1)) (prof n k T h) (f.b+1) (i+1) = val n k Y (i+1)-h) :
    Join f i s (prof n k S (h+1)) (prof n k T h) := by
  obtain ⟨x,y⟩ := q.exact (k:=k)
  simp only [Join,lo,hi]
  unfold prof
  rw [after.preserve l (by omega), after.preserve (j:=i+1) (by omega) (by omega)]
  constructor
  · by_cases neg : s<0
    · simp only [neg,if_true] at x ⊢; omega
    · simp only [neg,if_false] at x ⊢; omega
  · by_cases pos : 0<s
    · simp only [pos,if_true] at y ⊢; omega
    · simp only [pos,if_false] at y ⊢; omega

/-- Physical hypotheses for a layer after the initial core and O(1).
    The two complete-end sweeps are put in order from the left first.
    Coverage, rank identities, and the two endpoint estimates are input;
    no intermediate or terminal scalar recurrence is imposed. -/
inductive Physical (n : Nat) (f : Frame) (h : Int) (S T : Conf) : Frame → Nat → Prop
  | meeting {X Y Z : Conf} (i s : Int) (hl : f.a-1 ≤ i) (hr : i ≤ f.b)
      (L : f.r (f.a-1)) (R : f.r (f.b+1))
      (l : ∀ k:Nat, k≤n → LeadL f h k (prof n k S (h+1)))
      (r : ∀ k:Nat, k≤n → LeadR f h k (prof n k S (h+1)))
      (u : LR n (f.a-1) i S X) (v : RL n (f.b+1) (i+1) X Y)
      (q : Triple n i s Y Z) (after : Remote n (f.a-1) (f.b+1) Z T) :
      Physical n f h S T (complete f i s) (charge s)
  | pendingR {X : Conf} (L : f.r (f.a-1)) (C : ¬ f.r (f.b+1)) (B : ¬ f.r (f.b+2))
      (l : ∀ k:Nat, k≤n → LeadL f h k (prof n k S (h+1)))
      (c : ∀ k:Nat, k≤n → Import f (h+1) k (f.b+1) (f.b+1) (prof n k S (h+1)))
      (z : ∀ k:Nat, k≤n → Import f h k (f.b+1) (f.b+2) (prof n k T h))
      (u : LR n (f.a-1) (f.b+1) S X) (after : Remote n (f.a-1) f.b X T) :
      Physical n f h S T (right f) 0
  | pendingL {X : Conf} (R : f.r (f.b+1)) (C : ¬ f.r (f.a-1)) (B : ¬ f.r (f.a-2))
      (r : ∀ k:Nat, k≤n → LeadR f h k (prof n k S (h+1)))
      (c : ∀ k:Nat, k≤n → Import f (h+1) k (f.a-1) (f.a-1) (prof n k S (h+1)))
      (z : ∀ k:Nat, k≤n → Import f h k (f.a-1) (f.a-2) (prof n k T h))
      (v : RL n (f.b+1) (f.a-1) S X) (after : Remote n f.a (f.b+1) X T) :
      Physical n f h S T (left f) 0

theorem Physical.scalar {d : Nat} (p : Physical n f h S T g d) (hk : k≤n) :
    Wave f h k (prof n k S (h+1)) (prof n k T h) g d := by
  cases p with
  | @meeting X Y Z i s hl hr L R l r u v q after =>
    obtain ⟨a,b⟩ := scalarLR (P:=prof n k S (h+1)) (W:=prof n k T h)
      (h:=h) (k:=k) u (by intros; rfl) (by
        intro j hj ji
        unfold prof
        rw [after.preserve hj (by omega),q.same (by omega),fixedRL v (by omega)])
    obtain ⟨c,e⟩ := scalarRL (P:=prof n k S (h+1)) (W:=prof n k T h)
      (h:=h) (k:=k) v (by
        intro j ij jb
        unfold prof
        rw [fixedLR u (by omega)]) (by
        intro j ij jb
        unfold prof
        rw [after.preserve (by omega) jb,q.same (by omega)])
    rw [← fixedRL (k:=k) v (j:=i) (by omega)] at b
    exact .meeting i s hl hr L R (l k hk) (r k hk) a c
        (join_of_triple q after hl hr b e)
  | pendingR L C B l c z u after =>
    have y := scalarLR (P:=prof n k S (h+1)) (W:=prof n k T h)
      (h:=h) (k:=k) u (by intros; rfl) (by
        intro j a b
        unfold prof
        rw [after.preserve a (by omega)])
    exact .pendingR L C B (l k hk) (c k hk) (z k hk) y.1
  | pendingL R C B r c z v after =>
    have y := scalarRL (P:=prof n k S (h+1)) (W:=prof n k T h)
      (h:=h) (k:=k) v (by intros; rfl) (by
        intro j a b
        unfold prof
        rw [after.preserve (by omega) b])
    exact .pendingL R C B (r k hk) (c k hk) (z k hk) y.1

inductive Layers (n : Nat) (f : Frame) (S : Conf) :
    Frame → Nat → Nat → Int → Conf → Prop
  | start (h : Int) : Layers n f S f 0 0 h S
  | next {g g' t d e h X T} : Layers n f S g t d (h+1) X →
      Physical n g h X T g' e → Layers n f S g' (t+1) (d+e) h T

theorem Layers.scalar {d t : Nat} (p : Layers n f S g t d h T) (hk : k≤n) :
    Trace f k (prof n k S (h+t)) g t d h (prof n k T h) := by
  induction p with
  | start h => simpa using Trace.start (f:=f) (k:=k) (P:=prof n k S h) h
  | @next g g' t d e h X T _ w ih =>
    rw [show h+↑(t+1)=h+1+↑t by omega]
    exact .next ih (w.scalar hk)

theorem to_ledger {π : Nat → Nat} {m d : Nat}
    (first : ∀ k:Nat, k≤2*m+1 → Initial f m k (prof (2*m+1) k S (m-1 : Nat)))
    (p : Layers (2*m+1) f S g (m-1) d 0 T)
    (perm : IsPermutation π (2*m+1)) (settled : ∀ i, i<2*m+1 → T (π i) = i) :
    Ledger π m d f g := by
  intro k hk
  have u := p.scalar hk
  rw [Int.zero_add] at u
  exact ⟨_,_,first k hk,u,fun j _ t => finish perm settled j (by omega)⟩

/-- The upper bound conditional on physical layer normalization, first
    wave and exterior import facts. No final or intermediate bound on
    ordinary interior prefix errors is included in the hypotheses. -/
theorem from_layers {π : Nat → Nat} {m d : Nat}
    (start : Sound f) (free : f.tickets=[]) (lo : f.a=m) (hi : f.b=m+1)
    (hm : 0<m)
    (first : ∀ k:Nat, k≤2*m+1 → Initial f m k (prof (2*m+1) k S (m-1 : Nat)))
    (p : Layers (2*m+1) f S g (m-1) d 0 T)
    (perm : IsPermutation π (2*m+1)) (settled : ∀ i, i<2*m+1 → T (π i) = i) :
    inversions π (2*m+1) ≤ d+1 ∧ inversions π (2*m+1) ≤ m :=
  from_ledger start free lo hi hm perm (to_ledger first p perm settled)

#print axioms Remote.preserve
#print axioms Physical.scalar
#print axioms Layers.scalar
#print axioms to_ledger
#print axioms from_layers
end PaidHistory
