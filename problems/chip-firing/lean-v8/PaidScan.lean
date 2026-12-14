import PaidProfile
namespace PaidScan
open PaidProfile PaidLineage PaidBudget
open scoped Classical

def front (P W : Profile) (a j : Int) : Int :=
  if j=a then P a + 1 else W (j-1)

def back (P W : Profile) (b j : Int) : Int :=
  if j=b then P b + 1 else W (j+1)

def SweepLR (P W : Profile) (a i : Int) : Prop :=
  ∀ j, a ≤ j → j < i → W j ≤ max (front P W a j - 1) (P (j+1))

def SweepRL (P W : Profile) (b i : Int) : Prop :=
  ∀ j, i < j → j ≤ b → W j ≤ max (back P W b j - 1) (P (j-1))

/-- The complete directed sweep, including either empty sweep.
    No paid direction or new interior cap is assumed. -/
theorem scanLR {P W : Profile} {r M N : Flags} {a i h k : Int}
    (range : a ≤ i) (first : r a)
    (init : P a ≤ edge (a-h-k) (k-a-h) (M a))
    (src : ∀ j, a ≤ j → j < i →
      P (j+1) ≤ bank (j-h-k) (k-j-h) (r (j+1)) (M (j+1)))
    (marks : ∀ j, a ≤ j → j < i →
      (N j ↔ M (j+1) ∨ (r j ∧ ¬ r (j+1) ∧ M j)))
    (raw : SweepLR P W a i) :
    (∀ j, a ≤ j → j < i →
      W j ≤ bank (j-h-k) (k-j-h) (r (j+1)) (N j)) ∧
    front P W a i ≤ gate (i-h-k) (k-i-h) (r i) (M i) := by
  have consume : ∀ j, a ≤ j → j < i →
      front P W a j ≤ gate (j-h-k) (k-j-h) (r j) (M j) →
      W j ≤ bank (j-h-k) (k-j-h) (r (j+1)) (N j) := by
    intro j ha hi ub
    have t := marks j ha hi
    exact Int.le_trans (raw j ha hi) (pair _ _ _ _ _ _ _ _ _ ub (src j ha hi)
      (fun e => t.mpr (Or.inl e)) (fun w q z => t.mpr (Or.inr ⟨w,q,z⟩)))
  have advance : ∀ j, a ≤ j → j ≤ i →
      front P W a j ≤ gate (j-h-k) (k-j-h) (r j) (M j) := by
    intro j ha hi
    generalize e : (j-a).toNat = n
    induction n generalizing j with
    | zero =>
      have ej : j=a := by omega
      subst j
      have t := opening (a-h-k) (k-a-h) (r a) (M a) first
      rw [front,if_pos rfl]
      exact Int.le_trans (Int.add_le_add_right init 1) t
    | succ n ih =>
      have a' : a ≤ j-1 := by omega
      have b' : j-1 < i := by omega
      have step := consume (j-1) a' b' (ih (j-1) a' (by omega) (by omega))
      have copy := (marks (j-1) a' b').mp
      rw [show j-1+1=j by omega] at step copy
      rw [show j-1-h-k=j-h-k-1 by omega,show k-(j-1)-h=k-j-h+1 by omega] at step
      rw [front,if_neg (show j≠a by omega)]
      apply Int.le_trans step
      exact prepare _ _ _ _ _ (fun rj nj => (copy nj).resolve_right (fun ex => ex.2.1 rj))
  exact ⟨fun j ha hi => consume j ha hi (advance j ha (by omega)),advance i range (Int.le_refl _)⟩

/-- Reflection reuses the full sweep proof, not just its local update. -/
theorem scanRL {P W : Profile} {r M N : Flags} {b i h k : Int}
    (range : i ≤ b) (first : r b)
    (init : P b ≤ edge (k-b-h) (b-h-k) (M b))
    (src : ∀ j, i < j → j ≤ b →
      P (j-1) ≤ bank (k-j-h) (j-h-k) (r (j-1)) (M (j-1)))
    (marks : ∀ j, i < j → j ≤ b →
      (N j ↔ M (j-1) ∨ (r j ∧ ¬ r (j-1) ∧ M j)))
    (raw : SweepRL P W b i) :
    (∀ j, i < j → j ≤ b →
      W j ≤ bank (k-j-h) (j-h-k) (r (j-1)) (N j)) ∧
    back P W b i ≤ gate (k-i-h) (i-h-k) (r i) (M i) := by
  have rev := @scanLR (fun j => P (-j)) (fun j => W (-j))
    (fun j => r (-j)) (fun j => M (-j)) (fun j => N (-j)) (-b) (-i) h (-k)
    (by omega) (by simpa using first) (by
      simp only [Int.neg_neg, show -b-h- -k = k-b-h by omega, show -k- -b-h=b-h-k by omega]
      exact init) (by
      intro j l u
      simp only [show -(j+1) = -j-1 by omega, show j-h- -k = k- -j-h by omega,
          show -k-j-h = -j-h-k by omega]
      exact src (-j) (by omega) (by omega)) (by
      intro j l u
      simp only [show -(j+1) = -j-1 by omega]
      exact marks (-j) (by omega) (by omega)) (by
      intro j l u
      have t := raw (-j) (by omega) (by omega)
      simp only [front,Int.neg_neg,show -(j-1)= -j+1 by omega,
          show -(j+1) = -j-1 by omega]
      rw [back] at t
      have e : j= -b ↔ -j=b := by omega
      simp only [e]
      exact t)
  constructor
  · intro j l u
    have t := rev.1 (-j) (by omega) (by omega)
    simp only [Int.neg_neg,show -(-j+1)=j-1 by omega,
        show -j-h- -k = k-j-h by omega,show -k- -j-h=j-h-k by omega] at t
    exact t
  · have t := rev.2
    simp only [front,Int.neg_neg,show -(-i-1)=i+1 by omega,
        show -i-h- -k = k-i-h by omega,show -k- -i-h=i-h-k by omega,
        show -i= -b ↔ i=b by omega] at t
    exact t

def Env (f : Frame) (h k : Int) (P : Profile) : Prop :=
  ∀ j, f.a ≤ j → j ≤ f.b →
    P j ≤ roof (j-h-k) (k-j-h) (dir f j) (f.G j k)

def Old (f : Frame) (h k : Int) (P : Profile) (j : Int) : Prop :=
  ∃ d, (d≠0 ↔ f.r j) ∧ P j ≤ roof (j-(h+1)-k) (k-j-(h+1)) d (f.G j k)

theorem Env.old {f h k P} (u : Env f (h+1) k P) {j : Int}
    (a : f.a ≤ j) (b : j ≤ f.b) : Old f h k P j := by
  refine ⟨dir f j,?_,u j a b⟩
  unfold dir
  by_cases r : f.r j <;> simp [a,b,r] <;> omega

theorem Old.bankLR {f h k P j} (t : Old f h k P (j+1)) :
    P (j+1) ≤ bank (j-h-k) (k-j-h) (f.r (j+1)) (f.G (j+1) k) := by
  obtain ⟨d,e,u⟩ := t
  rw [show j+1-(h+1)-k=j-h-k by omega, show k-(j+1)-(h+1)=k-j-h-2 by omega] at u
  exact Int.le_trans u (source _ _ d _ _ e).1

theorem Old.bankRL {f h k P j} (t : Old f h k P (j-1)) :
    P (j-1) ≤ bank (k-j-h) (j-h-k) (f.r (j-1)) (f.G (j-1) k) := by
  obtain ⟨d,e,u⟩ := t
  rw [show j-1-(h+1)-k=j-h-k-2 by omega, show k-(j-1)-(h+1)=k-j-h by omega] at u
  exact Int.le_trans u (source _ _ d _ _ e).2

theorem carried {G f a b dl dr j k} (u : a ≤ j) (v : j ≤ b) :
    Carry G (Extend f a b dl dr) j k ↔ ∃ x, f x j ∧ G x k := by
  constructor
  · rintro ⟨x,h,m⟩
    rcases h with ⟨l,_⟩|⟨_,_,p⟩|⟨r,_⟩
    · omega
    · exact ⟨x,p,m⟩
    · omega
  · rintro ⟨x,h,m⟩
    exact ⟨x,Or.inr (Or.inl ⟨u,v,h⟩),m⟩

theorem carriedLR {G f a b dl dr j k r} (u : a ≤ j) (v : j ≤ b)
    (e : ∀ x, f x j ↔ LR r x j) :
    Carry G (Extend f a b dl dr) j k ↔ G (j+1) k ∨ (r j ∧ ¬ r (j+1) ∧ G j k) := by
  rw [carried u v]
  constructor
  · rintro ⟨x,h,p⟩
    rcases (e x).mp h with q|⟨q,l,r⟩
    · subst x; exact Or.inl p
    · subst x; exact Or.inr ⟨l,r,p⟩
  · rintro (p|⟨l,w,p⟩)
    · exact ⟨_,(e _).mpr (Or.inl rfl),p⟩
    · exact ⟨_,(e _).mpr (Or.inr ⟨rfl,l,w⟩),p⟩

theorem carriedRL {G f a b dl dr j k r} (u : a ≤ j) (v : j ≤ b)
    (e : ∀ x, f x j ↔ RL r x j) :
    Carry G (Extend f a b dl dr) j k ↔ G (j-1) k ∨ (r j ∧ ¬ r (j-1) ∧ G j k) := by
  rw [carried u v]
  constructor
  · rintro ⟨x,h,p⟩
    rcases (e x).mp h with q|⟨q,l,r⟩
    · subst x; exact Or.inl p
    · subst x; exact Or.inr ⟨l,r,p⟩
  · rintro (p|⟨l,w,p⟩)
    · exact ⟨_,(e _).mpr (Or.inl rfl),p⟩
    · exact ⟨_,(e _).mpr (Or.inr ⟨rfl,l,w⟩),p⟩

#print axioms scanLR
#print axioms scanRL
#print axioms Env.old
#print axioms Old.bankLR
#print axioms Old.bankRL
#print axioms carriedLR
#print axioms carriedRL
end PaidScan
