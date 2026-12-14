import PaidLineage
import PaidTerminal

/- Ordered source and payment accounting through arbitrary whole waves.
   Future exterior batches are placed on the two infinite exterior rays.
   A "ticket" is a proof witness covering a paid gap; the list need not
   be duplicate-free. Neither the ticket budget nor the order is assumed
   at the target. -/
namespace PaidBudget
open PaidLineage
open scoped Classical

structure Frame where
  G : Batch
  r : Flags
  a : Int
  b : Int
  pivot : Int
  tickets : List Int

structure Sound (f : Frame) : Prop where
  size : f.a ≤ f.b
  ordered : Ordered f.G
  narrow : Width f.G f.r
  cover : ∀ j, f.a ≤ j → j ≤ f.b → f.r j → j ∈ f.tickets

def augment (t : List Int) (i s : Int) : List Int :=
  if s < 0 then i :: t else if 0 < s then (i+1) :: t else t

def moving (i j : Int) := if j ≤ i then j-1 else j+1

def complete (f : Frame) (i s : Int) : Frame where
  a := f.a-1
  b := f.b+1
  G := Carry f.G (Extend (Meet f.r i s) (f.a-1) (f.b+1) 0 0)
  r := ExtendFlags f.r (Paid f.r i s) (f.a-1) (f.b+1) 0 0
  pivot := i
  tickets := augment (f.tickets.map (moving i)) i s

def right (f : Frame) : Frame where
  a := f.a-1
  b := f.b+1
  G := Carry f.G (Extend (LR f.r) (f.a-1) (f.b+1) 0 1)
  r := ExtendFlags f.r (fun j => f.r (j+1)) (f.a-1) (f.b+1) 0 1
  pivot := f.b+1
  tickets := f.tickets.map (fun j => j-1)

def left (f : Frame) : Frame where
  a := f.a-1
  b := f.b+1
  G := Carry f.G (Extend (RL f.r) (f.a-1) (f.b+1) (-1) 0)
  r := ExtendFlags f.r (fun j => f.r (j-1)) (f.a-1) (f.b+1) (-1) 0
  pivot := f.a-2
  tickets := f.tickets.map (fun j => j+1)

def charge (s : Int) : Nat := if s=0 then 0 else 1

/-- Each complete endpoint B0 is rigid, pending C and replacement B1
    are free. No bound on the number of ranks in a free batch is imposed. -/
inductive Step (f : Frame) : Frame → Nat → Prop
  | meeting (i s : Int) (hl : f.a-1 ≤ i) (hr : i ≤ f.b)
      (L : f.r (f.a-1)) (R : f.r (f.b+1)) :
      Step f (complete f i s) (charge s)
  | pendingR (L : f.r (f.a-1)) (C : ¬ f.r (f.b+1)) (B : ¬ f.r (f.b+2)) :
      Step f (right f) 0
  | pendingL (R : f.r (f.b+1)) (C : ¬ f.r (f.a-1)) (B : ¬ f.r (f.a-2)) :
      Step f (left f) 0

theorem interiorFlag {r p : Flags} {a b dl dr j : Int}
    (ha : a ≤ j) (hb : j ≤ b) :
    ExtendFlags r p a b dl dr j ↔ p j := by
  constructor
  · intro h
    rcases h with ⟨t,_⟩ | ⟨_,_,t⟩ | ⟨t,_⟩
    · omega
    · exact t
    · omega
  · intro h; exact Or.inr (Or.inl ⟨ha,hb,h⟩)

theorem augmented {j i s : Int} {t : List Int} (h : j ∈ t) :
    j ∈ augment t i s := by
  unfold augment
  split
  · exact List.mem_cons_of_mem _ h
  · split
    · exact List.mem_cons_of_mem _ h
    · exact h

theorem completeSound {f : Frame} (h : Sound f) {i s : Int}
    (hl : f.a-1 ≤ i) (hr : i ≤ f.b) : Sound (complete f i s) := by
  have ok := fullMeeting f.r (a:=f.a-1) (b:=f.b+1) (m:=i) (s:=s) hl (by omega)
  obtain ⟨ho,hw⟩ := ok.carry h.ordered h.narrow
  refine ⟨by change f.a-1 ≤ f.b+1; omega,ho,hw,?_⟩
  intro j ha hb hj
  change f.a-1 ≤ j at ha
  change j ≤ f.b+1 at hb
  change ExtendFlags f.r (Paid f.r i s) (f.a-1) (f.b+1) 0 0 j at hj
  change j ∈ augment (f.tickets.map (moving i)) i s
  rcases (interiorFlag ha hb).mp hj with ⟨lt,p⟩ | ⟨eq,neg⟩ | ⟨eq,pos⟩ | ⟨gt,p⟩
  · apply augmented
    apply List.mem_map.mpr
    exact ⟨j+1,h.cover _ (by omega) (by omega) p,by unfold moving; omega⟩
  · simp [augment,eq,neg]
  · simp [augment,eq,pos,show ¬ s < 0 by omega]
  · apply augmented
    apply List.mem_map.mpr
    exact ⟨j-1,h.cover _ (by omega) (by omega) p,by unfold moving; omega⟩

theorem rightSound {f : Frame} (h : Sound f) (C : ¬ f.r (f.b+1)) (B : ¬ f.r (f.b+2)) :
    Sound (right f) := by
  have ab := h.size
  have ok := pendingRight f.r (a:=f.a-1) (b:=f.b+1) (by omega)
  obtain ⟨ho,hw⟩ := ok.carry h.ordered h.narrow
  refine ⟨by change f.a-1 ≤ f.b+1; omega,ho,hw,?_⟩
  intro j ha hb hj
  change f.a-1 ≤ j at ha
  change j ≤ f.b+1 at hb
  change ExtendFlags f.r (fun j => f.r (j+1)) (f.a-1) (f.b+1) 0 1 j at hj
  have t : f.r (j+1) := (interiorFlag ha hb).mp hj
  have e1 : j+1 ≠ f.b+1 := by intro e; rw [e] at t; exact C t
  have e2 : j+1 ≠ f.b+2 := by intro e; rw [e] at t; exact B t
  change j ∈ f.tickets.map (fun x => x-1)
  exact List.mem_map.mpr ⟨j+1,h.cover _ (by omega) (by omega) t,by omega⟩

theorem leftSound {f : Frame} (h : Sound f) (C : ¬ f.r (f.a-1)) (B : ¬ f.r (f.a-2)) :
    Sound (left f) := by
  have ab := h.size
  have ok := pendingLeft f.r (a:=f.a-1) (b:=f.b+1) (by omega)
  obtain ⟨ho,hw⟩ := ok.carry h.ordered h.narrow
  refine ⟨by change f.a-1 ≤ f.b+1; omega,ho,hw,?_⟩
  intro j ha hb hj
  change f.a-1 ≤ j at ha
  change j ≤ f.b+1 at hb
  change ExtendFlags f.r (fun j => f.r (j-1)) (f.a-1) (f.b+1) (-1) 0 j at hj
  have t : f.r (j-1) := (interiorFlag ha hb).mp hj
  have e1 : j-1 ≠ f.a-1 := by intro e; rw [e] at t; exact C t
  have e2 : j-1 ≠ f.a-2 := by intro e; rw [e] at t; exact B t
  change j ∈ f.tickets.map (fun x => x+1)
  exact List.mem_map.mpr ⟨j-1,h.cover _ (by omega) (by omega) t,by omega⟩

theorem Step.sound {f g : Frame} {d : Nat} (u : Step f g d) (h : Sound f) :
    Sound g ∧ g.tickets.length = f.tickets.length + d ∧ d ≤ 1 ∧
    g.a=f.a-1 ∧ g.b=f.b+1 := by
  cases u with
  | meeting i s hl hr L R =>
    refine ⟨completeSound h hl hr,?_,?_,rfl,rfl⟩
    · simp only [complete,augment,charge]
      split
      · simp [show s ≠ 0 by omega]
      · split
        · simp [show s ≠ 0 by omega]
        · simp [show s=0 by omega]
    · unfold charge; split <;> omega
  | pendingR L C B => exact ⟨rightSound h C B,by simp [right],by omega,rfl,rfl⟩
  | pendingL R C B => exact ⟨leftSound h C B,by simp [left],by omega,rfl,rfl⟩



/-- A sequence of actual routing steps; d counts post-initial exceptions. -/
inductive Run (f : Frame) : Frame → Nat → Nat → Prop
  | start : Run f f 0 0
  | next {g g' t d e} : Run f g t d → Step g g' e → Run f g' (t+1) (d+e)

theorem Run.sound {f g : Frame} {t d : Nat} (u : Run f g t d) (h : Sound f) :
    Sound g ∧ g.tickets.length = f.tickets.length+d ∧ d ≤ t ∧
    g.a = f.a-t ∧ g.b = f.b+t := by
  induction u with
  | start => exact ⟨h,rfl,by omega,by omega,by omega⟩
  | next _ v ih =>
    obtain ⟨h1,e1,d1,a1,b1⟩ := ih
    obtain ⟨h2,e2,d2,a2,b2⟩ := v.sound h1
    exact ⟨h2, by omega, by omega, by omega, by omega⟩

noncomputable def dir (f : Frame) (i : Int) : Int :=
  if f.a ≤ i ∧ i ≤ f.b ∧ f.r i then
    if i ≤ f.pivot then -1 else 1
  else 0

theorem direction_order (f : Frame) {i j : Int} (h : i < j) :
    0 < dir f i → dir f j < 0 → False := by
  unfold dir
  intro x y
  split at x <;> split at y <;> omega

open PaidTerminal in
theorem cover_count (n : Nat) (t : List Int) (x : Nat → Int)
    (small : ∀ i, i < n → x i ≤ 1)
    (covered : ∀ i, i < n → 0 < x i → (i:Int) ∈ t) :
    total n x ≤ t.length := by
  induction t generalizing x with
  | nil =>
    have h := sum_nonpos (f:=x) (n:=n) (by
      intro i hi
      by_cases p : 0 < x i
      · have b := covered i hi p
        contradiction
      · omega)
    simpa using h
  | cons a t ih =>
    let y := fun i : Nat => if (i:Int)=a then (0:Int) else x i
    have r := ih y (by
      intro i hi
      have k := small i hi
      unfold y
      omega) (by
      intro i hi p
      unfold y at p
      split at p
      · omega
      · rcases List.mem_cons.mp (covered i hi p) with e | e
        · contradiction
        · exact e)
    have s := sum_single (n:=n) (f:=fun i => x i - y i) (by
      intro i hi
      have k := small i hi
      simp only [y]
      omega) (by
      intro i j lt hj xp yp
      simp only [y] at xp yp
      omega)
    rw [minus] at s
    rw [List.length_cons]
    omega

open PaidTerminal in
theorem ticket_bound {f : Frame} (h : Sound f) (n : Nat) :
    total n (paid (dir f)) ≤ f.tickets.length := by
  apply cover_count
  · intro i _
    unfold paid
    omega
  · intro i _ hi
    unfold paid dir at hi
    by_cases x : f.a ≤ i ∧ (i:Int) ≤ f.b ∧ f.r i
    · exact h.cover _ x.1 x.2.1 x.2.2
    · simp [x] at hi

open PaidTerminal in
theorem conditional_upper {π : Nat → Nat} {m d : Nat} {f g : Frame}
    (start : Sound f) (free : f.tickets=[]) (hm : 0 < m)
    (u : Run f g (m-1) d) (perm : IsPermutation π (2*m+1))
    (terminal : ∀ j k, j ≤ 2*m+1 → k ≤ 2*m+1 →
       phi π j k ≤ cap (dir g) g.G j k) :
    inversions π (2*m+1) ≤ d+1 ∧ inversions π (2*m+1) ≤ m := by
  obtain ⟨last,e,ds,_,_⟩ := u.sound start
  rw [free,List.length_nil] at e
  have bound := ticket_bound last (2*m+1)
  have cert : Certificate π (2*m+1) (dir g) g.G :=
    ⟨terminal,last.ordered,direction_order g⟩
  exact odd_upper cert perm (by omega) (by omega)

#print axioms Step.sound
#print axioms Run.sound
#print axioms ticket_bound
#print axioms conditional_upper
end PaidBudget
