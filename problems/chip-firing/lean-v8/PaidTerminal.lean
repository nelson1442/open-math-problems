import Lean
/- Conditional endpoint theorem for PaidGaps. Both positions and labels in
   the permutation are zero-based; gaps and rank prefix sizes are not shifted. -/
namespace PaidTerminal

def total (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | j+1 => total j f + f j

theorem plus (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n h => simp only [total]; omega

theorem minus (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i - g i) = total n f - total n g := by
  induction n with
  | zero => rfl
  | succ n h => simp only [total]; omega

theorem allZero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n h => simp [total,h]

theorem ext {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i hi => h i (by omega))
    have e' := h n (by omega)
    simp only [total, e, e']

theorem changeOrder (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp only [total,allZero]
  | succ n ih =>
    change total n (fun i => total m (f i)) + total m (f n) =
      total m (fun j => total n (fun i => f i j) + f n j)
    rw [plus m (fun j => total n (fun i => f i j)) (f n),ih]

theorem sum_nonpos {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → f i ≤ 0) : total n f ≤ 0 := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    simp only [total]
    omega

theorem sum_single {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → f i ≤ 1)
    (hu : ∀ i j, i < j → j < n → 0 < f i → 0 < f j → False) :
    total n f ≤ 1 := by
  induction n with
  | zero => change (0:Int) ≤ 1; omega
  | succ n ih =>
    simp only [total]
    by_cases hp : 0 < f n
    · have a := sum_nonpos (n := n) (f := f) (by
        intro i hi
        by_cases u : 0 < f i
        · exact (hu i n hi (by omega) u hp).elim
        · omega)
      have b := h n (by omega)
      omega
    · have h1 := ih (fun i hi => h i (by omega))
                    (fun i j h1 h2 => hu i j h1 (by omega))
      omega

def count (π : Nat → Nat) (j k : Nat) : Int :=
  total j (fun i => if π i < k then 1 else 0)

theorem step (π : Nat → Nat) (j k : Nat) :
    count π (j+1) k = count π j k + (if π j < k then 1 else 0) := by rfl

theorem count_formula (π : Nat → Nat) (j k : Nat) :
    count π j k = (((List.range j).map π).countP (fun v => decide (v < k)) : Int) := by
  induction j with
  | zero => rfl
  | succ j h =>
    rw [step,h,List.range_succ,List.map_append,List.countP_append]
    by_cases v : π j < k <;> simp [v]

theorem diagonal (j k : Nat) : count id j k = (min j k : Nat) := by
  induction j with
  | zero => simp [count,total]
  | succ j h =>
    rw [step,h]
    simp only [id]
    split <;> omega

theorem count_upper (π : Nat → Nat) (j k : Nat) : count π j k ≤ j := by
  induction j with
  | zero => exact Int.le_refl 0
  | succ j h => rw [step]; split <;> omega

theorem wider (π : Nat → Nat) (j k l : Nat) (h : k ≤ l) : count π j k ≤ count π j l := by
  induction j with
  | zero => exact Int.le_refl 0
  | succ j ih =>
    rw [step,step]
    split <;> split <;> omega

theorem gap_grows (π : Nat → Nat) (j n k l : Nat) (hj : j ≤ n) (h : k ≤ l) :
    count π j l - count π j k ≤ count π n l - count π n k := by
  induction n with
  | zero =>
    obtain rfl : j=0 := by omega
    exact Int.le_refl _
  | succ n ih =>
    by_cases eq : j=n+1
    · subst j; exact Int.le_refl _
    · have step' := ih (by omega)
      rw [step π n l,step π n k]
      split <;> split <;> omega

def IsPermutation (π : Nat → Nat) (n : Nat) :=
  ((List.range n).map π).Perm (List.range n)

theorem image {π n} (h : IsPermutation π n) {i : Nat} (hi : i < n) :
    π i < n := by
  unfold IsPermutation at h
  exact List.mem_range.mp (h.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

theorem whole {π n} (h : IsPermutation π n) {k : Nat} (hk : k ≤ n) :
    count π n k = k := by
  unfold IsPermutation at h
  have cap := diagonal n k
  rw [count_formula,List.map_id] at cap
  rw [count_formula,h.countP_eq,cap]
  omega

theorem slope {π n} (h : IsPermutation π n) {j k l : Nat}
    (hj : j ≤ n) (hkl : k ≤ l) (hl : l ≤ n) :
    count π j l - count π j k ≤ (l:Int)-k := by
  have t := gap_grows π j n k l hj hkl
  rw [whole h hl,whole h (by omega : k ≤ n)] at t
  exact t

def crossing (π : Nat → Nat) (i j : Nat) : Int :=
  if i < j ∧ j ≤ π i then 1 else 0

def displacement (π : Nat → Nat) (i : Nat) : Int :=
  max 0 ((π i : Int) - i)

def deficit (π : Nat → Nat) (j : Nat) : Int :=
  (j : Int) - count π j j

theorem cross_row_aux (π : Nat → Nat) (i n : Nat) :
    total n (crossing π i) = max 0 ((min (π i+1) n : Nat) - (i+1 : Int)) := by
  induction n with
  | zero => simp [total]; omega
  | succ n ih =>
    rw [total,ih]
    unfold crossing
    split <;> omega

theorem cross_col_aux (π : Nat → Nat) (j n : Nat) :
    total n (fun i => crossing π i j) =
      (min n j : Nat) - count π (min n j) j := by
  induction n with
  | zero => simp [total,count]
  | succ n ih =>
    rw [total,ih]
    unfold crossing
    by_cases h : n < j
    · rw [Nat.min_eq_left (by omega : n+1 ≤ j),Nat.min_eq_left (by omega : n ≤ j),step]
      split <;> split <;> omega
    · rw [Nat.min_eq_right (by omega : j ≤ n+1),Nat.min_eq_right (by omega : j ≤ n)]
      split <;> omega

theorem cuts_eq_displacement {π n} (h : IsPermutation π n) :
    total n (displacement π) = total n (deficit π) := by
  have rows : total n (fun i => total n (crossing π i)) = total n (displacement π) := by
    apply ext
    intro i hi
    have hpi := image h hi
    rw [cross_row_aux]
    unfold displacement
    omega
  have cols : total n (fun j => total n (fun i => crossing π i j)) = total n (deficit π) := by
    apply ext
    intro j hj
    rw [cross_col_aux,Nat.min_eq_right (by omega : j ≤ n)]
    rfl
  exact rows.symm.trans ((changeOrder n n (crossing π)).trans cols)

/-- Literal number of positions j > i with π j < π i. -/
def downs (π : Nat → Nat) (n i : Nat) : Int :=
  total n (fun j => if i < j ∧ π j < π i then 1 else 0)

def inversions (π : Nat → Nat) (n : Nat) : Int := total n (downs π n)

theorem after_aux (π : Nat → Nat) (n i k : Nat) :
    total n (fun j => if i ≤ j ∧ π j < k then 1 else 0) =
      count π n k - count π (min i n) k := by
  induction n with
  | zero => simp [total,count]
  | succ n ih =>
    rw [total,ih,step π n k]
    by_cases h : n < i
    · rw [Nat.min_eq_right (by omega : n+1 ≤ i),Nat.min_eq_right (by omega : n ≤ i),
          step π n k]
      split <;> split <;> omega
    · rw [Nat.min_eq_left (by omega : i ≤ n+1),Nat.min_eq_left (by omega : i ≤ n)]
      split <;> split <;> omega

theorem downs_eq {π n} (h : IsPermutation π n) {i : Nat} (hi : i < n) :
    downs π n i = (π i : Int) - count π i (π i) := by
  have t := after_aux π n (i+1) (π i)
  rw [whole h (by have a := image h hi; omega : π i ≤ n),
      Nat.min_eq_left (by omega : i+1 ≤ n),step π i (π i)] at t
  unfold downs
  simpa using t

abbrev Batch := Int → Int → Prop
abbrev Direction := Int → Int
def paid (p : Direction) (j : Nat) : Int := if p j = 0 then 0 else 1
def phi (π : Nat → Nat) (j k : Nat) : Int :=
  (j:Int) + k - 2 * count π j k

open scoped Classical
noncomputable def cap (p : Direction) (G : Batch) (j k : Nat) : Int :=
  max (max ((j:Int)-k+(if p j < 0 then 2 else 0))
           ((k:Int)-j+(if 0 < p j then 2 else 0)))
      (1 + paid p j + (if G j k then 1 else 0))

structure Certificate (π : Nat → Nat) (n : Nat) (p : Direction) (G : Batch) : Prop where
  bound : ∀ j k, j ≤ n → k ≤ n → phi π j k ≤ cap p G j k
  ordered : ∀ {i j k l : Int}, i < j → G i k → G j l → l ≤ k
  directed : ∀ {i j : Int}, i < j → 0 < p i → p j < 0 → False

variable {π : Nat → Nat} {n : Nat} {p : Direction} {G : Batch}

theorem diagonal_bound (c : Certificate π n p G) {j : Nat} (hj : j ≤ n) :
    deficit π j ≤ 1 := by
  have t := c.bound j j hj hj
  unfold phi cap paid at t
  unfold deficit
  omega

theorem force_mark (c : Certificate π n p G) {j : Nat}
    (hj : j ≤ n) (h : paid p j < deficit π j) :
    p j = 0 ∧ G j j := by
  have t := c.bound j j hj hj
  unfold phi cap paid at t
  unfold deficit paid at h
  by_cases hm : G j j
  · refine ⟨?_,hm⟩
    omega
  · simp only [hm, if_false] at t
    omega

def Hidden (π : Nat → Nat) (j : Nat) : Prop :=
  π j = j ∧ deficit π j = 1

/-- A covered fixed point contributes precisely one inversion; all other
    inversions are captured by ordinary positive displacement. -/
theorem contribution (c : Certificate π n p G) (h : IsPermutation π n)
    {j : Nat} (hj : j < n) :
    downs π n j = displacement π j + (if Hidden π j then 1 else 0) := by
  have h1 := diagonal_bound c (by omega : j ≤ n)
  have h2 := diagonal_bound c (by omega : j+1 ≤ n)
  have h3 := count_upper π j j
  rw [downs_eq h hj]
  unfold Hidden displacement deficit at *
  rw [step π j (j+1)] at h2
  rcases Nat.lt_trichotomy (π j) j with lt | eq | gt
  · have slope' := slope h (by omega : j+1 ≤ n) (by omega : π j ≤ j)
                            (by omega : j ≤ n)
    rw [step π j j,step π j (π j)] at slope'
    have k := whole h (by omega : π j ≤ n)
    have a := gap_grows π j n 0 (π j) (by omega) (by omega)
    have zero : ∀ t, count π t 0 = 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => simp [step,ih]
    rw [zero j,zero n] at a
    omega
  · rw [eq]
    omega
  · have a := wider π j (j+1) (π j) (by omega)
    have b := count_upper π j (π j)
    omega

theorem hidden_heights (h : IsPermutation π n) {j : Nat}
    (hj : j < n) (a : Hidden π j) :
    phi π j (j+1)=3 ∧ phi π (j+1) j=3 := by
  obtain ⟨eq,d⟩ := a
  unfold deficit at d
  have s := slope h (by omega : j+1 ≤ n) (by omega : j ≤ j+1) (by omega)
  have m := wider π j j (j+1) (by omega)
  rw [step π j j,step π j (j+1),eq] at s
  unfold phi
  rw [step π j j,eq]
  omega

theorem hidden_paid (c : Certificate π n p G) (h : IsPermutation π n) {j : Nat}
    (hj : j < n) (a : Hidden π j) :
    p j ≠ 0 ∧ p (j+1:Nat) ≠ 0 ∧ (G j (j+1:Nat) ∨ G (j+1:Nat) j) := by
  obtain ⟨left,right⟩ := hidden_heights h hj a
  have l := c.bound j (j+1) (by omega) (by omega)
  have r := c.bound (j+1) j (by omega) (by omega)
  rw [left] at l
  rw [right] at r
  have la : p j ≠ 0 ∧ (0 < p j ∨ G j (j+1:Nat)) := by
    unfold cap paid at l
    by_cases g : G j (j+1:Nat)
    · exact ⟨by omega, Or.inr g⟩
    · simp only [g, if_false] at l
      exact ⟨by omega, Or.inl (by omega)⟩
  have ra : p (j+1:Nat) ≠ 0 ∧ (p (j+1:Nat)<0 ∨ G (j+1:Nat) j) := by
    unfold cap paid at r
    by_cases g : G (j+1:Nat) j
    · exact ⟨by omega, Or.inr g⟩
    · simp only [g, if_false] at r
      exact ⟨by omega, Or.inl (by omega)⟩
  refine ⟨la.1,ra.1,?_⟩
  rcases la.2 with x | g
  · rcases ra.2 with y | g'
    · exact (c.directed (by omega) x y).elim
    · exact Or.inr g'
  · exact Or.inl g

/-- Two consecutive covered fixed points force distance-two heights of
    four, which require a forbidden positive-before-negative direction. -/
theorem adjacent (c : Certificate π n p G) (h : IsPermutation π n) {j : Nat}
    (hj : j+1 < n) (a : Hidden π j) (b : Hidden π (j+1)) : False := by
  obtain ⟨eq,d⟩ := a
  obtain ⟨eq',_⟩ := b
  unfold deficit at d
  have s := slope h (by omega : j+2 ≤ n) (by omega : j ≤ j+2) (by omega)
  have m := wider π j j (j+2) (by omega)
  rw [step π (j+1) j,step π (j+1) (j+2),step π j j,step π j (j+2),eq,eq'] at s
  have L : phi π j (j+2) = 4 := by
    unfold phi
    omega
  have R : phi π (j+2) j = 4 := by
    unfold phi
    rw [step π (j+1) j,step π j j,eq,eq']
    omega
  have l := c.bound j (j+2) (by omega) (by omega)
  have r := c.bound (j+2) j (by omega) (by omega)
  rw [L] at l
  rw [R] at r
  have hl : 0 < p j := by unfold cap paid at l; omega
  have hr : p (j+2:Nat) < 0 := by unfold cap paid at r; omega
  exact c.directed (by omega) hl hr

theorem no_cross (c : Certificate π n p G)
    {i j k l : Int} (h : G i k) (h' : G j l) (a : i < j) (b : k < l) : False := by
  have t := c.ordered a h h'
  omega

theorem hidden_unique (c : Certificate π n p G) (h : IsPermutation π n)
    {i j : Nat} (hij : i < j) (hj : j < n) (a : Hidden π i) (b : Hidden π j) :
    False := by
  by_cases e : j=i+1
  · subst j
    exact adjacent c h hj a b
  obtain ⟨_,_,x⟩ := hidden_paid c h (by omega) a
  obtain ⟨_,_,y⟩ := hidden_paid c h hj b
  rcases x with x | x <;> rcases y with y | y <;>
    exact no_cross c x y (by omega) (by omega)

theorem no_free_hidden (c : Certificate π n p G) (h : IsPermutation π n)
    {i j : Nat} (hi : i < n) (hj : j < n)
    (a : paid p i < deficit π i) (b : Hidden π j) : False := by
  obtain ⟨u,t⟩ := force_mark c (by omega) a
  obtain ⟨v,w,x⟩ := hidden_paid c h hj b
  have g1 : i ≠ j := by intro e; subst i; exact v u
  have g2 : i ≠ j+1 := by intro e; subst i; exact w u
  by_cases lt : i < j
  · rcases x with x | x <;> exact no_cross c t x (by omega) (by omega)
  · rcases x with x | x <;> exact no_cross c x t (by omega) (by omega)

noncomputable def extra (π : Nat → Nat) (p : Direction) (j : Nat) : Int :=
  deficit π j + (if Hidden π j then 1 else 0) - paid p j

theorem extra_bound (c : Certificate π n p G) (h : IsPermutation π n)
    {i : Nat} (hi : i < n) : extra π p i ≤ 1 := by
  have d := diagonal_bound c (by omega : i ≤ n)
  unfold extra paid
  by_cases a : Hidden π i
  · have t := (hidden_paid c h hi a).1
    simp only [t, a, if_true, if_false]
    omega
  · simp only [a,if_false]
    omega

theorem extra_choice {j : Nat} (h : 0 < extra π p j) :
    paid p j < deficit π j ∨ Hidden π j := by
  by_cases a : Hidden π j
  · exact Or.inr a
  · unfold extra at h
    simp only [a,if_false] at h
    exact Or.inl (by omega)

theorem extra_unique (c : Certificate π n p G) (h : IsPermutation π n)
    (i j : Nat) (hij : i<j) (hj : j<n) (a : 0 < extra π p i) (b : 0 < extra π p j) :
    False := by
  rcases extra_choice a with x | x <;> rcases extra_choice b with y | y
  · exact no_cross c (force_mark c (by omega) x).2 (force_mark c (by omega) y).2
      (by omega) (by omega)
  · exact no_free_hidden c h (by omega) hj x y
  · exact no_free_hidden c h hj (by omega) y x
  · exact hidden_unique c h hij hj x y

theorem accounted (c : Certificate π n p G) (h : IsPermutation π n) :
    inversions π n - total n (paid p) = total n (extra π p) := by
  unfold inversions extra
  rw [ext (n:=n) (f:=downs π n)
       (g:=fun j => displacement π j + (if Hidden π j then 1 else 0))
       (fun j hj => contribution c h hj)]
  rw [plus,cuts_eq_displacement h,minus,plus]

/-- For an actual permutation satisfying the terminal cap and both orders,
    its literal pair inversion count is at most the number of paid gaps
    plus one. The terminal argument needs no singleton-width hypothesis. -/
theorem endpoint (c : Certificate π n p G) (h : IsPermutation π n) :
    inversions π n ≤ total n (paid p) + 1 := by
  have h1 := accounted c h
  have h2 := sum_single (f:=extra π p) (n:=n)
                (fun _ hi => extra_bound c h hi) (extra_unique c h)
  omega

theorem odd_upper {m d : Nat} (c : Certificate π (2*m+1) p G)
    (h : IsPermutation π (2*m+1))
    (ht : total (2*m+1) (paid p) ≤ d) (hd : d < m) :
    inversions π (2*m+1) ≤ d+1 ∧ inversions π (2*m+1) ≤ m := by
  have t := endpoint c h
  omega

#print axioms cuts_eq_displacement
#print axioms downs_eq
#print axioms diagonal_bound
#print axioms contribution
#print axioms force_mark
#print axioms hidden_paid
#print axioms adjacent
#print axioms hidden_unique
#print axioms no_free_hidden
#print axioms extra_unique
#print axioms accounted
#print axioms endpoint
#print axioms odd_upper
end PaidTerminal
