import PaidScan
namespace PaidWave
open PaidProfile PaidLineage PaidBudget PaidScan
open scoped Classical

def LeadL (f : Frame) (h k : Int) (P : Profile) : Prop :=
  let a := f.a-1
  P a ≤ edge (a-h-k) (k-a-h) (f.G a k)

def LeadR (f : Frame) (h k : Int) (P : Profile) : Prop :=
  let b := f.b+1
  P b ≤ edge (k-b-h) (b-h-k) (f.G b k)

def Import (f : Frame) (h k j x : Int) (P : Profile) : Prop :=
  P j ≤ roof (j-h-k) (k-j-h) 0 (f.G x k)

def Join (f : Frame) (i s : Int) (P W : Profile) : Prop :=
  let u := front P W (f.a-1) i
  let v := back P W (f.b+1) (i+1)
  W i ≤ max (u-1) (if s<0 then v else v-2) ∧
  W (i+1) ≤ max (v-1) (if 0<s then u else u-2)

theorem dirLT {f : Frame} {j : Int} {R : Prop} [Decidable R]
    (l : f.a ≤ j) (r : j ≤ f.b) (p : j ≤ f.pivot) (u : f.r j ↔ R) :
    dir f j = if R then -1 else 0 := by
  by_cases h : R <;> simp [dir,l,r,p,u,h]

theorem dirGT {f : Frame} {j : Int} {R : Prop} [Decidable R]
    (l : f.a ≤ j) (r : j ≤ f.b) (p : f.pivot < j) (u : f.r j ↔ R) :
    dir f j = if R then 1 else 0 := by
  by_cases h : R <;> simp [dir,l,r,show ¬j≤f.pivot by omega,u,h]

theorem interiorMeet {f : Frame} {j i s : Int}
    (l : f.a-1 ≤ j) (r : j ≤ f.b+1) :
    (complete f i s).r j ↔ Paid f.r i s j := interiorFlag l r

theorem leftMark {f : Frame} {i s k : Int}
    (hl : f.a-1 ≤ i) (hr : i ≤ f.b) :
    (if s<0 then f.r (i+1) ∧ f.G (i+1) k else f.r i ∧ f.G i k) →
       (complete f i s).G i k := by
  intro z
  apply (carried hl (by omega : i ≤ f.b+1)).mpr
  split at z
  · exact ⟨i+1,Or.inr (Or.inl ⟨rfl,z.1,Or.inl ⟨by omega,rfl⟩⟩),z.2⟩
  · exact ⟨i,Or.inr (Or.inl ⟨rfl,z.1,Or.inr ⟨by omega,rfl⟩⟩),z.2⟩

theorem rightMark {f : Frame} {i s k : Int}
    (hl : f.a-1 ≤ i) (hr : i ≤ f.b) :
    (if 0<s then f.r i ∧ f.G i k else f.r (i+1) ∧ f.G (i+1) k) →
       (complete f i s).G (i+1) k := by
  intro z
  apply (carried (by omega : f.a-1 ≤ i+1) (by omega : i+1 ≤ f.b+1)).mpr
  split at z
  · exact ⟨i,Or.inr (Or.inr (Or.inl ⟨rfl,z.1,Or.inl ⟨by omega,rfl⟩⟩)),z.2⟩
  · exact ⟨i+1,Or.inr (Or.inr (Or.inl ⟨rfl,z.1,Or.inr ⟨by omega,rfl⟩⟩)),z.2⟩

theorem completeEnv {f : Frame} {h k i s : Int} {P W : Profile}
    (old : Env f (h+1) k P) (hl : f.a-1 ≤ i) (hr : i ≤ f.b)
    (L : f.r (f.a-1)) (R : f.r (f.b+1))
    (l : LeadL f h k P) (r : LeadR f h k P)
    (lr : SweepLR P W (f.a-1) i) (rl : SweepRL P W (f.b+1) (i+1))
    (meet : Join f i s P W) :
    Env (complete f i s) h k W := by
  obtain ⟨u,gu⟩ := @scanLR P W f.r (fun j => f.G j k)
    (fun j => (complete f i s).G j k) (f.a-1) i h k hl L l
    (fun j a b => (old.old (by omega : f.a≤j+1) (by omega)).bankLR)
    (by
      intro j a b
      apply carriedLR a (by omega : j ≤ f.b+1)
      intro x
      simp [Meet,b,show j≠i by omega,show j≠i+1 by omega,show ¬ i+1<j by omega]) lr
  obtain ⟨v,gv⟩ := @scanRL P W f.r (fun j => f.G j k)
    (fun j => (complete f i s).G j k) (f.b+1) (i+1) h k (by omega) R r
    (fun j a b => (old.old (by omega : f.a≤j-1) (by omega)).bankRL)
    (by
      intro j a b
      apply carriedRL (by omega : f.a-1 ≤ j) b
      intro x
      simp [Meet,a,show j≠i by omega,show j≠i+1 by omega,show ¬ j<i by omega]) rl
  rw [show k-(i+1)-h=k-i-h-1 by omega,show i+1-h-k=i-h-k+1 by omega] at gv
  have term := meet_cap _ _ _ _ _ _ s _ _ _ _ _ _ gu gv meet.1 meet.2
      (leftMark hl hr) (rightMark hl hr)
  intro j a b
  change f.a-1 ≤ j at a
  change j ≤ f.b+1 at b
  have active := interiorMeet (i:=i) (s:=s) a b
  by_cases lo : j < i
  · have d : dir (complete f i s) j = (if f.r (j+1) then -1 else 0) := by
      apply dirLT a b (show j≤i by omega)
      rw [active]
      simp [Paid,lo,show j≠i by omega,show j≠i+1 by omega,show ¬ i+1<j by omega]
    rw [d,← (bank_direction _ _ _ _).1]
    exact u j a lo
  by_cases hi : i+1 < j
  · have d : dir (complete f i s) j = (if f.r (j-1) then 1 else 0) := by
      apply dirGT a b (show i<j by omega)
      rw [active]
      simp [Paid,hi,show j≠i by omega,show j≠i+1 by omega,show ¬j<i by omega]
    rw [d,← (bank_direction _ _ _ _).2]
    exact v j hi b
  by_cases c : j=i
  · subst j
    have d : dir (complete f i s) i = (if s<0 then -1 else 0) := by
      apply dirLT a b (show i≤i by omega)
      rw [active]
      simp [Paid,show ¬ i+1<i by omega] <;> omega
    rw [d]
    exact term.1
  · have eq : j=i+1 := by omega
    subst j
    have d : dir (complete f i s) (i+1) = (if 0<s then 1 else 0) := by
      apply dirGT a b (show i<i+1 by omega)
      rw [active]
      simp [Paid,show ¬ i+1<i by omega] <;> omega
    rw [d,show k-(i+1)-h=k-i-h-1 by omega,show i+1-h-k=i-h-k+1 by omega]
    exact term.2

theorem pendingREnv {f : Frame} {h k : Int} {P W : Profile}
    (ab : f.a ≤ f.b) (old : Env f (h+1) k P)
    (L : f.r (f.a-1)) (C : ¬ f.r (f.b+1)) (B : ¬ f.r (f.b+2))
    (l : LeadL f h k P) (c : Import f (h+1) k (f.b+1) (f.b+1) P)
    (z : Import f h k (f.b+1) (f.b+2) W)
    (lr : SweepLR P W (f.a-1) (f.b+1)) : Env (right f) h k W := by
  have marks : ∀ j, f.a-1 ≤ j → j ≤ f.b+1 →
      ((right f).G j k ↔ f.G (j+1) k ∨
        (f.r j ∧ ¬ f.r (j+1) ∧ f.G j k)) :=
    fun j a b => carriedLR a b (fun _ => Iff.rfl)
  have u := (@scanLR P W f.r (fun j => f.G j k)
    (fun j => (right f).G j k) (f.a-1) (f.b+1) h k (by omega) L l
    (by
      intro j a b
      apply Old.bankLR
      by_cases t : j+1=f.b+1
      · rw [t]
        exact ⟨0, by simp [C], c⟩
      · exact old.old (by omega) (by omega))
    (fun j a b => marks j a (by omega)) lr).1
  intro j a b
  change f.a-1 ≤ j at a
  change j ≤ f.b+1 at b
  have d : dir (right f) j = (if f.r (j+1) then -1 else 0) :=
    dirLT a b b (interiorFlag (p:=fun t => f.r (t+1)) a b)
  rw [d]
  by_cases t : j=f.b+1
  · subst j
    have e := marks (f.b+1) a b
    rw [show f.b+1+1=f.b+2 by omega] at e ⊢
    simp only [C,false_and,or_false] at e
    rw [if_neg B,propext e]
    exact z
  · rw [← (bank_direction _ _ _ _).1]
    exact u j a (by omega)

theorem pendingLEnv {f : Frame} {h k : Int} {P W : Profile}
    (ab : f.a ≤ f.b) (old : Env f (h+1) k P)
    (R : f.r (f.b+1)) (C : ¬ f.r (f.a-1)) (B : ¬ f.r (f.a-2))
    (r : LeadR f h k P) (c : Import f (h+1) k (f.a-1) (f.a-1) P)
    (z : Import f h k (f.a-1) (f.a-2) W)
    (rl : SweepRL P W (f.b+1) (f.a-1)) : Env (left f) h k W := by
  have marks : ∀ j, f.a-1 ≤ j → j ≤ f.b+1 →
      ((left f).G j k ↔ f.G (j-1) k ∨
        (f.r j ∧ ¬ f.r (j-1) ∧ f.G j k)) :=
    fun j a b => carriedRL a b (fun _ => Iff.rfl)
  have u := (@scanRL P W f.r (fun j => f.G j k)
    (fun j => (left f).G j k) (f.b+1) (f.a-1) h k (by omega) R r
    (by
      intro j a b
      apply Old.bankRL
      by_cases t : j-1=f.a-1
      · rw [t]
        exact ⟨0, by simp [C], c⟩
      · exact old.old (by omega) (by omega))
    (fun j a b => marks j (by omega) b) rl).1
  intro j a b
  change f.a-1 ≤ j at a
  change j ≤ f.b+1 at b
  have d : dir (left f) j = (if f.r (j-1) then 1 else 0) :=
    dirGT a b (by change f.a-2 < j; omega) (interiorFlag (p:=fun t => f.r (t-1)) a b)
  rw [d]
  by_cases t : j=f.a-1
  · subst j
    have e := marks (f.a-1) a b
    rw [show f.a-1-1=f.a-2 by omega] at e ⊢
    simp only [C,false_and,or_false] at e
    rw [if_neg B,propext e]
    exact z
  · rw [← (bank_direction _ _ _ _).2]
    exact u j (by omega) b

/-- Recurrences for one rank cut. h is the remaining number of layers
    *after* this wave. The lead and import hypotheses are needed only on
    the exteriors; the conclusion about all interior gaps is derived. -/
inductive Wave (f : Frame) (h k : Int) (P W : Profile) : Frame → Nat → Prop
  | meeting (i s : Int) (hl : f.a-1 ≤ i) (hr : i ≤ f.b)
      (L : f.r (f.a-1)) (R : f.r (f.b+1)) (l : LeadL f h k P) (r : LeadR f h k P)
      (lr : SweepLR P W (f.a-1) i) (rl : SweepRL P W (f.b+1) (i+1))
      (meet : Join f i s P W) : Wave f h k P W (complete f i s) (charge s)
  | pendingR (L : f.r (f.a-1)) (C : ¬ f.r (f.b+1)) (B : ¬ f.r (f.b+2))
      (l : LeadL f h k P) (c : Import f (h+1) k (f.b+1) (f.b+1) P)
      (z : Import f h k (f.b+1) (f.b+2) W)
      (lr : SweepLR P W (f.a-1) (f.b+1)) : Wave f h k P W (right f) 0
  | pendingL (R : f.r (f.b+1)) (C : ¬ f.r (f.a-1)) (B : ¬ f.r (f.a-2))
      (r : LeadR f h k P) (c : Import f (h+1) k (f.a-1) (f.a-1) P)
      (z : Import f h k (f.a-1) (f.a-2) W)
      (rl : SweepRL P W (f.b+1) (f.a-1)) : Wave f h k P W (left f) 0

theorem Wave.propagate {f g : Frame} {h k : Int} {P W : Profile} {d : Nat}
    (w : Wave f h k P W g d) (ab : f.a ≤ f.b) (old : Env f (h+1) k P) :
    Step f g d ∧ Env g h k W := by
  cases w with
  | meeting i s hl hr L R l r lr rl meet =>
    exact ⟨.meeting i s hl hr L R,completeEnv old hl hr L R l r lr rl meet⟩
  | pendingR L C B l c z lr =>
    exact ⟨.pendingR L C B,pendingREnv ab old L C B l c z lr⟩
  | pendingL R C B r c z rl =>
    exact ⟨.pendingL R C B,pendingLEnv ab old R C B r c z rl⟩

inductive Trace (f : Frame) (k : Int) (P : Profile) :
    Frame → Nat → Nat → Int → Profile → Prop
  | start (h : Int) : Trace f k P f 0 0 h P
  | next {g g' t d e h V W} :
      Trace f k P g t d (h+1) V → Wave g h k V W g' e → Trace f k P g' (t+1) (d+e) h W

theorem Trace.propagate {f g : Frame} {k h : Int} {P W : Profile} {t d : Nat}
    (u : Trace f k P g t d h W) (start : Sound f) (first : Env f (h+t) k P) :
    Run f g t d ∧ Env g h k W := by
  induction u with
  | start => exact ⟨.start,by simpa using first⟩
  | @next g g' t d e h V W _ wave ih =>
    rw [show h+↑(t+1)=h+1+↑t by omega] at first
    obtain ⟨run,env⟩ := ih first
    obtain ⟨s,z⟩ := wave.propagate (run.sound start).1.size env
    exact ⟨.next run s,z⟩

#print axioms completeEnv
#print axioms pendingREnv
#print axioms pendingLEnv
#print axioms Wave.propagate
#print axioms Trace.propagate
end PaidWave
