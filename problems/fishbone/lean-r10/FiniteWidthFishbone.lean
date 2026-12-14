import Lean

/- Finite-width fishbone theorem, uniform finite width only.
   Target: Hollom and Shaw, Conjecture 4.3, arXiv:2511.13709, p. 11.
   Full statement without custom predicates: finiteWidthFishbone at the bottom.
   This file uses only Lean's standard distribution; no Mathlib.
   A multi-module version and reproducibility audit are provided separately.
   This is not the unrestricted finite antichain condition. -/

-- work/Fishbone/Basic.lean
set_option autoImplicit false

namespace Fishbone

universe u

/-- The three partial order laws, bundled with the weak relation.
    No decidability, finiteness or nonemptiness instance is required. -/
structure Poset (P : Type u) where
  le : P → P → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  antisymm : ∀ {x y}, le x y → le y x → x = y

variable {P : Type u}

def Incomp (O : Poset P) (x y : P) : Prop :=
  (¬ O.le x y) ∧ (¬ O.le y x)

def IsChain (O : Poset P) (C : P → Prop) : Prop :=
  ∀ x y, C x → C y → O.le x y ∨ O.le y x

def IsAntichain (O : Poset P) (A : P → Prop) : Prop :=
  ∀ x y, A x → A y → O.le x y → x = y

/-- Repetition in f is allowed. The indices, not necessarily the values,
    must differ. There is no required direction on the pair of indices. -/
def WidthLE (O : Poset P) (w : Nat) : Prop :=
  ∀ f : Fin (w + 1) → P, ∃ i j, i ≠ j ∧ O.le (f i) (f j)

/-- No injection of w+1 points into A. This also rules out infinite A. -/
def AtMost (A : P → Prop) (w : Nat) : Prop :=
  ∀ f : Fin (w + 1) → P, (∀ i, A (f i)) → ∃ i j, i ≠ j ∧ f i = f j

def UniformWidth (O : Poset P) : Prop :=
  ∃ w : Nat, ∀ A : P → Prop, IsAntichain O A → AtMost A w

structure Represents (O : Poset P) (r : P → P) : Prop where
  idem : ∀ x, r (r x) = r x
  chain : ∀ x y, O.le (r x) (r y) ∨ O.le (r y) (r x)
  anti : ∀ x y, r x = r y → O.le x y → x = y

def ExactlyOne {α : Type u} (p : α → Prop) : Prop :=
  ∃ a, p a ∧ ∀ b, p b → b = a

/-- Rows are actual subsets. Cover gives a unique part for every point.
    The meeting condition also rules out empty parts. -/
structure IsSpine (O : Poset P) (C : P → Prop) (rows : (P → Prop) → Prop) : Prop where
  chain : IsChain O C
  cover : ∀ x, ExactlyOne (fun R => rows R ∧ R x)
  anti : ∀ R, rows R → IsAntichain O R
  meet : ∀ R, rows R → ExactlyOne (fun c => C c ∧ R c)

def HasSpine (O : Poset P) : Prop :=
  ∃ C : P → Prop, ∃ rows : (P → Prop) → Prop, IsSpine O C rows

def FishboneTarget : Prop :=
  ∀ (P : Type u) (O : Poset P) (w : Nat), WidthLE O w → ∃ r : P → P, Represents O r

def FishboneRowsTarget : Prop :=
  ∀ (P : Type u) (O : Poset P), UniformWidth O → HasSpine O

variable {O : Poset P} {r : P → P}

/-- The published nonempty-intersection wording and the unique-point
    wording agree for the very same chain and family of rows. -/
theorem isSpine_iff_meets (O : Poset P) (C : P → Prop) (rows : (P → Prop) → Prop) :
    IsSpine O C rows ↔ IsChain O C ∧
      (∀ x, ExactlyOne (fun R => rows R ∧ R x)) ∧
      (∀ R, rows R → IsAntichain O R) ∧
      (∀ R, rows R → ∃ c, C c ∧ R c) := by
  constructor
  · intro s
    refine ⟨s.chain, s.cover, s.anti, ?_⟩
    intro R hr
    let ⟨c, hc, _⟩ := s.meet R hr
    exact ⟨c, hc⟩
  · intro h
    let ⟨chain, cover, anti, meets⟩ := h
    refine ⟨chain, cover, anti, ?_⟩
    intro R hr
    let ⟨c, hc, rc⟩ := meets R hr
    refine ⟨c, ⟨hc, rc⟩, ?_⟩
    intro d hd
    cases chain d c hd.1 hc with
    | inl dc => exact anti R hr d c hd.2 rc dc
    | inr cd => exact (anti R hr c d rc hd.2 cd).symm

theorem widthLE_iff (O : Poset P) (w : Nat) :
    WidthLE O w ↔ ∀ A : P → Prop, IsAntichain O A → AtMost A w := by
  constructor
  · intro hw A ha f hf
    let ⟨i, j, ne, le⟩ := hw f
    exact ⟨i, j, ne, ha _ _ (hf i) (hf j) le⟩
  · intro bound f
    apply Classical.byContradiction
    intro noPair
    let A : P → Prop := fun x => ∃ i, f i = x
    have anti : IsAntichain O A := by
      intro x y hx hy hxy
      let ⟨i, hi⟩ := hx
      let ⟨j, hj⟩ := hy
      have le : O.le (f i) (f j) := by
        rw [hi, hj]
        exact hxy
      have eq : i = j := Classical.byContradiction (fun ne => noPair ⟨i, j, ne, le⟩)
      exact hi.symm.trans ((congrArg f eq).trans hj)
    let ⟨i, j, ne, same⟩ := bound A anti f (fun i => ⟨i, rfl⟩)
    apply noPair
    refine ⟨i, j, ne, ?_⟩
    rw [same]
    exact O.refl _

theorem widthZero_iff (O : Poset P) : WidthLE O 0 ↔ ∀ _ : P, False := by
  constructor
  · intro hw x
    let ⟨i, j, ne, _⟩ := hw (fun _ => x)
    have unique (k : Fin 1) : k = ⟨0, Nat.lt_succ_self 0⟩ := by
      cases k with
      | mk n hn =>
        have eq : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
        subst n
        rfl
    exact ne ((unique i).trans (unique j).symm)
  · intro empty f
    exact False.elim (empty (f ⟨0, Nat.lt_succ_self 0⟩))

def Fixed (r : P → P) (c : P) : Prop := r c = c

def Row (r : P → P) (c x : P) : Prop := r x = c

def Rows (r : P → P) (R : P → Prop) : Prop :=
  ∃ c, Fixed r c ∧ R = Row r c

theorem Represents.fixed_iff_range (h : Represents O r) (c : P) :
    Fixed r c ↔ ∃ x, r x = c := by
  constructor
  · intro hc
    exact ⟨c, hc⟩
  · intro hc
    let ⟨x, hx⟩ := hc
    rw [← hx]
    exact h.idem x

theorem Represents.spine (h : Represents O r) : IsSpine O (Fixed r) (Rows r) := by
  constructor
  · intro x y hx hy
    have cmp := h.chain x y
    have hx' : r x = x := hx
    have hy' : r y = y := hy
    rw [hx', hy'] at cmp
    exact cmp
  · intro x
    refine ⟨Row r (r x), ⟨⟨r x, h.idem x, rfl⟩, rfl⟩, ?_⟩
    intro R hr
    let ⟨c, _, eq⟩ := hr.1
    have mem : R x := hr.2
    rw [eq] at mem
    have rx : r x = c := mem
    exact eq.trans (congrArg (Row r) rx.symm)
  · intro R hr
    let ⟨c, _, eq⟩ := hr
    rw [eq]
    intro x y hx hy le
    exact h.anti x y (Eq.trans hx (Eq.symm hy)) le
  · intro R hr
    let ⟨c, hc, eq⟩ := hr
    rw [eq]
    refine ⟨c, ⟨hc, hc⟩, ?_⟩
    intro d hd
    have fd : r d = d := hd.1
    exact fd.symm.trans hd.2

theorem Represents.hasSpine (h : Represents O r) : HasSpine O :=
  ⟨Fixed r, Rows r, h.spine⟩

/-- Recover both the chosen chain and the original unordered family of parts. -/
theorem IsSpine.representatives {C : P → Prop} {rows : (P → Prop) → Prop}
    (s : IsSpine O C rows) :
    ∃ r : P → P, Represents O r ∧ (∀ c, C c ↔ Fixed r c) ∧
      (∀ R, rows R ↔ Rows r R) := by
  let block (x : P) := Classical.choose (s.cover x)
  have mem (x : P) : rows (block x) ∧ block x x :=
    (Classical.choose_spec (s.cover x)).1
  have unique (x : P) (R : P → Prop) (hr : rows R) (hx : R x) : R = block x :=
    (Classical.choose_spec (s.cover x)).2 R ⟨hr, hx⟩
  let r (x : P) := Classical.choose (s.meet (block x) (mem x).1)
  have hit (x : P) : C (r x) ∧ block x (r x) :=
    (Classical.choose_spec (s.meet (block x) (mem x).1)).1
  have fixes (c : P) : C c ↔ Fixed r c := by
    constructor
    · intro hc
      exact ((Classical.choose_spec (s.meet (block c) (mem c).1)).2 c
        ⟨hc, (mem c).2⟩).symm
    · intro hc
      have eq : r c = c := hc
      exact eq ▸ (hit c).1
  have fiber (c : P) (hc : C c) : block c = Row r c := by
    apply funext
    intro x
    apply propext
    constructor
    · intro hx
      have eq := unique x (block c) (mem c).1 hx
      have member : block x c := eq ▸ (mem c).2
      exact ((Classical.choose_spec (s.meet (block x) (mem x).1)).2 c
        ⟨hc, member⟩).symm
    · intro hx
      have eq : r x = c := hx
      have member : block x c := eq ▸ (hit x).2
      have same := unique c (block x) (mem x).1 member
      exact same ▸ (mem x).2
  have parts (R : P → Prop) : rows R ↔ Rows r R := by
    constructor
    · intro hr
      let ⟨c, hc, _⟩ := s.meet R hr
      exact ⟨c, (fixes c).mp hc.1, (unique c R hr hc.2).trans (fiber c hc.1)⟩
    · intro hr
      let ⟨c, fc, eq⟩ := hr
      rw [eq, ← fiber c ((fixes c).mpr fc)]
      exact (mem c).1
  have idem (x : P) : r (r x) = r x := (fixes (r x)).mp (hit x).1
  refine ⟨r, ⟨idem, fun x y => s.chain _ _ (hit x).1 (hit y).1, ?_⟩, fixes, parts⟩
  intro x y same le
  have row : rows (Row r (r y)) := (parts _).mpr ⟨r y, idem y, rfl⟩
  exact s.anti _ row x y same rfl le

theorem representatives_iff_spine (O : Poset P) :
    (∃ r : P → P, Represents O r) ↔ HasSpine O := by
  constructor
  · intro h
    let ⟨_, hr⟩ := h
    exact hr.hasSpine
  · intro h
    let ⟨_, _, s⟩ := h
    let ⟨r, hr, _⟩ := s.representatives
    exact ⟨r, hr⟩

theorem targets_iff : FishboneTarget.{u} ↔ FishboneRowsTarget.{u} := by
  constructor
  · intro maps P O hw
    let ⟨w, bound⟩ := hw
    exact (representatives_iff_spine O).mp (maps P O w ((widthLE_iff O w).mpr bound))
  · intro spines P O w hw
    exact (representatives_iff_spine O).mpr (spines P O ⟨w, (widthLE_iff O w).mp hw⟩)

end Fishbone

-- work/Fishbone/Finite.lean
set_option autoImplicit false

namespace Fishbone

universe u

def HasListing (P : Type u) : Prop :=
  ∃ xs : List P, ∀ x : P, x ∈ xs

variable {P : Type u} {O : Poset P}

/-- Length counts vertices. Only strict steps can increase the length. -/
inductive Ending (O : Poset P) : Nat → P → Prop where
  | one (x : P) : Ending O 1 x
  | step {n : Nat} {x y : P} :
      Ending O n x → O.le x y → x ≠ y → Ending O (n + 1) y

private theorem removeOne {x : P} {xs : List P} (mem : x ∈ xs) :
    ∃ ys : List P, ys.length + 1 = xs.length ∧
      ∀ z, z ∈ xs → z ≠ x → z ∈ ys := by
  induction mem with
  | head xs =>
    refine ⟨xs, rfl, ?_⟩
    intro z hz ne
    cases hz with
    | head => exact False.elim (ne rfl)
    | tail _ h => exact h
  | tail a _ ih =>
    let ⟨ys, len, keep⟩ := ih
    refine ⟨a :: ys, congrArg Nat.succ len, ?_⟩
    intro z hz ne
    cases hz with
    | head => exact List.Mem.head _
    | tail _ h => exact List.Mem.tail _ (keep z h ne)

/-- Remove the top vertex. Its strict predecessor's entire lower cone
    remains covered, even if the input list has repetitions. -/
theorem Ending.bound {n : Nat} {x : P} (p : Ending O n x) :
    ∀ xs : List P, (∀ z, O.le z x → z ∈ xs) → n ≤ xs.length := by
  induction p with
  | one x =>
    intro xs cover
    let ⟨ys, len, _⟩ := removeOne (cover x (O.refl x))
    rw [← len]
    exact Nat.succ_le_succ (Nat.zero_le ys.length)
  | @step n x y _ le ne ih =>
    intro xs cover
    let ⟨ys, len, keep⟩ := removeOne (cover y (O.refl y))
    rw [← len]
    apply Nat.succ_le_succ
    apply ih ys
    intro z hz
    refine keep z (cover z (O.trans hz le)) ?_
    intro eq
    have back : O.le y x := eq ▸ hz
    exact ne (O.antisymm le back)

private theorem boundedGreatest (p : Nat → Prop) (b : Nat)
    (someHit : ∃ n, p n) (bound : ∀ n, p n → n ≤ b) :
    ∃ m, p m ∧ ∀ n, p n → n ≤ m := by
  induction b with
  | zero =>
    let ⟨n, hn⟩ := someHit
    have eq := Nat.eq_zero_of_le_zero (bound n hn)
    exact ⟨0, eq ▸ hn, bound⟩
  | succ b ih =>
    by_cases last : p (Nat.succ b)
    · exact ⟨_, last, bound⟩
    · apply ih
      intro n hn
      apply Nat.le_of_lt_succ
      exact Nat.lt_of_le_of_ne (bound n hn) (fun eq => last (eq ▸ hn))

def RankSpec (O : Poset P) (rank : P → Nat) : Prop :=
  ∀ x, Ending O (rank x) x ∧ ∀ n, Ending O n x → n ≤ rank x

variable {rank : P → Nat}

theorem RankSpec.strict (s : RankSpec O rank) {x y : P}
    (le : O.le x y) (ne : x ≠ y) : rank x < rank y :=
  (s y).2 _ (Ending.step (s x).1 le ne)

theorem RankSpec.equal (s : RankSpec O rank) {x y : P}
    (le : O.le x y) (same : rank x = rank y) : x = y :=
  Classical.byContradiction (fun ne => Nat.ne_of_lt (s.strict le ne) same)

/-- Every prefix of a longest path to its endpoint is itself longest
    to its own endpoint. Extract one comparable witness for every rank. -/
theorem RankSpec.trail (s : RankSpec O rank) {n : Nat} {x : P}
    (p : Ending O n x) : rank x = n →
    ∃ C : P → Prop, IsChain O C ∧ (∀ z, C z → O.le z x) ∧
      ∀ i : Nat, 1 ≤ i → i ≤ n → ∃ z, C z ∧ rank z = i := by
  induction p with
  | one x =>
    intro eq
    refine ⟨fun z => z = x, ?_, ?_, ?_⟩
    · intro a b ha hb
      rw [ha, hb]
      exact Or.inl (O.refl x)
    · intro z hz
      rw [hz]
      exact O.refl x
    · intro i lo hi
      exact ⟨x, rfl, eq.trans (Nat.le_antisymm lo hi)⟩
  | @step n x y prev le ne ih =>
    intro last
    have upper : rank x < n + 1 := by
      rw [← last]
      exact s.strict le ne
    have tight : rank x = n :=
      Nat.le_antisymm (Nat.le_of_lt_succ upper) ((s x).2 n prev)
    let ⟨C, chain, below, visit⟩ := ih tight
    refine ⟨fun z => C z ∨ z = y, ?_, ?_, ?_⟩
    · intro a b ha hb
      cases ha with
      | inl ca =>
        cases hb with
        | inl cb => exact chain a b ca cb
        | inr byEq =>
          rw [byEq]
          exact Or.inl (O.trans (below a ca) le)
      | inr ay =>
        rw [ay]
        cases hb with
        | inl cb => exact Or.inr (O.trans (below b cb) le)
        | inr byEq =>
          rw [byEq]
          exact Or.inl (O.refl y)
    · intro z hz
      cases hz with
      | inl cz => exact O.trans (below z cz) le
      | inr zy =>
        rw [zy]
        exact O.refl y
    · intro i lo hi
      by_cases top : i = n + 1
      · exact ⟨y, Or.inr rfl, last.trans top.symm⟩
      · let ⟨z, cz, rz⟩ := visit i lo (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi top))
        exact ⟨z, Or.inl cz, rz⟩

/-- The rank construction only needs a uniform finite bound on path length.
    This is a height lemma. Width has a different role in the global target. -/
theorem boundedHeightRepresentatives (O : Poset P) (b : Nat)
    (fits : ∀ n x, Ending O n x → n ≤ b) : ∃ r : P → P, Represents O r := by
  by_cases inhabited : ∃ _ : P, True
  · let ⟨a, _⟩ := inhabited
    have greatest (x : P) := boundedGreatest (fun n => Ending O n x) b
      ⟨1, Ending.one x⟩ (fun n => fits n x)
    let rank (x : P) := Classical.choose (greatest x)
    have s : RankSpec O rank := fun x => Classical.choose_spec (greatest x)
    let ⟨m, ⟨top, long⟩, maximum⟩ :=
      boundedGreatest (fun n => ∃ x, Ending O n x) b ⟨1, a, Ending.one a⟩
        (fun n h => Exists.elim h (fun x hx => fits n x hx))
    have cap (x : P) : rank x ≤ m := maximum _ ⟨x, (s x).1⟩
    have eq : rank top = m := Nat.le_antisymm (cap top) ((s top).2 _ long)
    let ⟨C, chain, _, visit⟩ := s.trail long eq
    have pick (x : P) : ∃ z, C z ∧ rank z = rank x :=
      visit (rank x) ((s x).2 1 (Ending.one x)) (cap x)
    let r (x : P) := Classical.choose (pick x)
    have hit (x : P) : C (r x) ∧ rank (r x) = rank x := Classical.choose_spec (pick x)
    refine ⟨r, ⟨?_, fun x y => chain _ _ (hit x).1 (hit y).1, ?_⟩⟩
    · intro x
      cases chain _ _ (hit (r x)).1 (hit x).1 with
      | inl le => exact s.equal le (hit (r x)).2
      | inr le => exact (s.equal le (hit (r x)).2.symm).symm
    · intro x y same le
      exact s.equal le ((hit x).2.symm.trans ((congrArg rank same).trans (hit y).2))
  · exact ⟨fun x => x, ⟨fun _ => rfl,
      fun x _ => False.elim (inhabited ⟨x, True.intro⟩), fun _ _ eq _ => eq⟩⟩

theorem finiteRepresentatives (O : Poset P) (finite : HasListing P) :
    ∃ r : P → P, Represents O r := by
  let ⟨xs, cover⟩ := finite
  apply boundedHeightRepresentatives O xs.length
  intro n x p
  exact p.bound xs (fun z _ => cover z)

theorem finiteSpine (O : Poset P) (finite : HasListing P) : HasSpine O :=
  (representatives_iff_spine O).mp (finiteRepresentatives O finite)

end Fishbone

-- work/Fishbone/Suborders.lean
set_option autoImplicit false

namespace Fishbone

universe u v
variable {P : Type u} {Q : Type v} {O : Poset P} {r : P → P}

theorem subEq {K : P → Prop} {x y : Subtype K} (eq : x.val = y.val) : x = y := by
  cases x with
  | mk a _ =>
    cases y with
    | mk b _ =>
      have eq' : a = b := eq
      cases eq'
      rfl

def Poset.induced (O : Poset P) (K : P → Prop) : Poset (Subtype K) where
  le := fun x y => O.le x.val y.val
  refl := fun x => O.refl x.val
  trans := fun h k => O.trans h k
  antisymm := fun h k => subEq (O.antisymm h k)

def Poset.dual (O : Poset P) : Poset P where
  le := fun x y => O.le y x
  refl := O.refl
  trans := fun h k => O.trans k h
  antisymm := fun h k => O.antisymm k h

theorem WidthLE.induced {w : Nat} (hw : WidthLE O w) (K : P → Prop) :
    WidthLE (O.induced K) w := by
  intro f
  let ⟨i, j, ne, le⟩ := hw (fun i => (f i).val)
  exact ⟨i, j, ne, le⟩

theorem WidthLE.dual {w : Nat} (hw : WidthLE O w) : WidthLE O.dual w := by
  intro f
  let ⟨i, j, ne, le⟩ := hw f
  exact ⟨j, i, fun eq => ne eq.symm, le⟩

theorem Represents.dual (h : Represents O r) : Represents O.dual r :=
  ⟨h.idem, fun x y => h.chain y x, fun x y eq le => (h.anti y x eq.symm le).symm⟩

/-- Restrict to any union of whole rows. Closure under r alone suffices. -/
theorem Represents.restrict (h : Represents O r) (K : P → Prop)
    (closed : ∀ x, K x → K (r x)) :
    ∃ t : Subtype K → Subtype K, Represents (O.induced K) t ∧
      ∀ x, (t x).val = r x.val := by
  let t (x : Subtype K) : Subtype K := ⟨r x.val, closed x.val x.property⟩
  refine ⟨t, ⟨?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x
    exact subEq (h.idem x.val)
  · intro x y
    exact h.chain x.val y.val
  · intro x y same le
    exact subEq (h.anti x.val y.val (congrArg Subtype.val same) le)

/-- Glue functions defined on complementary subtypes, with both equations.
    No decidable membership assumption on K is needed. -/
theorem splitMap (K : P → Prop) (inside : Subtype K → Q)
    (outside : {x : P // ¬ K x} → Q) :
    ∃ f : P → Q, (∀ x : Subtype K, f x.val = inside x) ∧
      (∀ x : {x : P // ¬ K x}, f x.val = outside x) := by
  have pick (x : P) : ∃ y : Q, (∀ h : K x, y = inside ⟨x, h⟩) ∧
      (∀ h : ¬ K x, y = outside ⟨x, h⟩) := by
    by_cases hx : K x
    · exact ⟨inside ⟨x, hx⟩, fun _ => rfl, fun h => False.elim (h hx)⟩
    · exact ⟨outside ⟨x, hx⟩, fun h => False.elim (hx h), fun _ => rfl⟩
  exact ⟨fun x => Classical.choose (pick x),
    fun x => (Classical.choose_spec (pick x.val)).1 x.property,
    fun x => (Classical.choose_spec (pick x.val)).2 x.property⟩

end Fishbone

-- work/Fishbone/Rows.lean
set_option autoImplicit false

namespace Fishbone

universe u v
variable {P : Type u} {O : Poset P}

/-- Glue the supplied maps without changing any of their rows. Cross-piece
    comparability suffices, including sums in either orientation. -/
theorem glueSeparated {I : Type v} (O : Poset P) (tag : P → I)
    (apart : ∀ x y, tag x ≠ tag y → O.le x y ∨ O.le y x)
    (r : ∀ i, {x : P // tag x = i} → {x : P // tag x = i})
    (ok : ∀ i, Represents (O.induced (fun x => tag x = i)) (r i)) :
    ∃ s : P → P, Represents O s ∧
      ∀ i (a : {x : P // tag x = i}), s a.val = (r i a).val := by
  let s (x : P) := (r (tag x) ⟨x, rfl⟩).val
  have evalAt (i : I) (a : {x : P // tag x = i}) : s a.val = (r i a).val := by
    cases a with
    | mk x hx =>
      cases hx
      rfl
  have stays (x : P) : tag (s x) = tag x := (r (tag x) ⟨x, rfl⟩).property
  refine ⟨s, ⟨?_, ?_, ?_⟩, evalAt⟩
  · intro x
    let a : {z : P // tag z = tag x} := ⟨x, rfl⟩
    exact (evalAt (tag x) (r (tag x) a)).trans
      (congrArg Subtype.val ((ok (tag x)).idem a))
  · intro x y
    by_cases same : tag x = tag y
    · let b : {z : P // tag z = tag x} := ⟨y, same.symm⟩
      have sy : s y = (r (tag x) b).val := evalAt (tag x) b
      rw [sy]
      exact (ok (tag x)).chain ⟨x, rfl⟩ b
    · exact apart (s x) (s y) (fun eq => same ((stays x).symm.trans (eq.trans (stays y))))
  · intro x y same le
    have ty : tag y = tag x :=
      (stays y).symm.trans ((congrArg tag same.symm).trans (stays x))
    let b : {z : P // tag z = tag x} := ⟨y, ty⟩
    have sy : s y = (r (tag x) b).val := evalAt (tag x) b
    exact congrArg Subtype.val ((ok (tag x)).anti ⟨x, rfl⟩ b (subEq (same.trans sy)) le)

variable {K : P → Prop} {r : Subtype K → Subtype K}
  {e : {x : P // ¬ K x} → Subtype (Fixed r)} {s : P → P}

structure Restores (K : P → Prop) (r : Subtype K → Subtype K)
    (e : {x : P // ¬ K x} → Subtype (Fixed r)) (s : P → P) : Prop where
  kept : ∀ a : Subtype K, s a.val = (r a).val
  added : ∀ x : {x : P // ¬ K x}, s x.val = (e x).val.val

/-- Inject discarded points into fixed points of the retained map.
    Eligibility is a test against the entire old row. -/
theorem insertRows (h : Represents (O.induced K) r)
    (e : {x : P // ¬ K x} → Subtype (Fixed r))
    (inj : ∀ x y, e x = e y → x = y)
    (whole : ∀ x a, r a = (e x).val → Incomp O x.val a.val) :
    ∃ s : P → P, Represents O s ∧ Restores K r e s := by
  let ⟨t, old, fresh⟩ := splitMap K r (fun x => (e x).val)
  let s (x : P) := (t x).val
  have fixed (x : P) : r (t x) = t x := by
    by_cases hx : K x
    · have eq : t x = r ⟨x, hx⟩ := old ⟨x, hx⟩
      rw [eq]
      exact h.idem _
    · have eq : t x = (e ⟨x, hx⟩).val := fresh ⟨x, hx⟩
      rw [eq]
      exact (e ⟨x, hx⟩).property
  refine ⟨s, ⟨?_, ?_, ?_⟩, ⟨fun a => congrArg Subtype.val (old a),
    fun x => congrArg Subtype.val (fresh x)⟩⟩
  · intro x
    exact congrArg Subtype.val ((old (t x)).trans (fixed x))
  · intro x y
    have cmp := h.chain (t x) (t y)
    rw [fixed x, fixed y] at cmp
    exact cmp
  · intro x y same le
    have eq : t x = t y := subEq same
    by_cases hx : K x
    · have tx : t x = r ⟨x, hx⟩ := old ⟨x, hx⟩
      by_cases hy : K y
      · have ty : t y = r ⟨y, hy⟩ := old ⟨y, hy⟩
        exact congrArg Subtype.val
          (h.anti ⟨x, hx⟩ ⟨y, hy⟩ (tx.symm.trans (eq.trans ty)) le)
      · have ty : t y = (e ⟨y, hy⟩).val := fresh ⟨y, hy⟩
        have inc := whole ⟨y, hy⟩ ⟨x, hx⟩ (tx.symm.trans (eq.trans ty))
        exact False.elim (inc.2 le)
    · have tx : t x = (e ⟨x, hx⟩).val := fresh ⟨x, hx⟩
      by_cases hy : K y
      · have ty : t y = r ⟨y, hy⟩ := old ⟨y, hy⟩
        have inc := whole ⟨x, hx⟩ ⟨y, hy⟩ (ty.symm.trans (eq.symm.trans tx))
        exact False.elim (inc.1 le)
      · have ty : t y = (e ⟨y, hy⟩).val := fresh ⟨y, hy⟩
        have joined : e ⟨x, hx⟩ = e ⟨y, hy⟩ := subEq (tx.symm.trans (eq.trans ty))
        exact congrArg Subtype.val (inj _ _ joined)

theorem Restores.fixed_iff (h : Restores K r e s) (z : P) :
    Fixed s z ↔ ∃ a : Subtype K, a.val = z ∧ Fixed r a := by
  constructor
  · intro hz
    have eq : s z = z := hz
    by_cases kz : K z
    · let a : Subtype K := ⟨z, kz⟩
      exact ⟨a, rfl, subEq (x := r a) (y := a) ((h.kept a).symm.trans eq)⟩
    · let x : {x : P // ¬ K x} := ⟨z, kz⟩
      have ez : (e x).val.val = z := (h.added x).symm.trans eq
      exact False.elim (kz (ez ▸ (e x).val.property))
  · intro old
    let ⟨a, eq, fixed⟩ := old
    rw [← eq]
    exact (h.kept a).trans (congrArg Subtype.val fixed)

/-- A reservation excludes all insertions into this row. Equality is
    expressed pointwise in the ambient carrier, including the new points. -/
theorem Restores.protectedRow (h : Restores K r e s) (c : Subtype K)
    (reserved : ∀ x, (e x).val ≠ c) (z : P) :
    Row s c.val z ↔ ∃ a : Subtype K, a.val = z ∧ Row r c a := by
  constructor
  · intro hz
    have eq : s z = c.val := hz
    by_cases kz : K z
    · let a : Subtype K := ⟨z, kz⟩
      exact ⟨a, rfl, subEq (x := r a) (y := c) ((h.kept a).symm.trans eq)⟩
    · let x : {x : P // ¬ K x} := ⟨z, kz⟩
      exact False.elim (reserved x (subEq ((h.added x).symm.trans eq)))
  · intro old
    let ⟨a, eq, row⟩ := old
    rw [← eq]
    exact (h.kept a).trans (congrArg Subtype.val row)

end Fishbone

-- work/Fishbone/Maximal.lean
set_option autoImplicit false

namespace Fishbone.Maximal

universe u
variable {α : Type u}

def Incl (s t : α → Prop) : Prop := ∀ x, s x → t x

def Nested (F : (α → Prop) → Prop) : Prop :=
  ∀ s t, F s → F t → Incl s t ∨ Incl t s

def UnionOf (F : (α → Prop) → Prop) (x : α) : Prop :=
  ∃ s, F s ∧ s x

private theorem transIncl {s t v : α → Prop} (st : Incl s t) (tv : Incl t v) :
    Incl s v := fun x hx => tv x (st x hx)

private theorem eqIncl {s t : α → Prop} (st : Incl s t) (ts : Incl t s) : s = t :=
  funext (fun x => propext ⟨st x, ts x⟩)

private theorem intoUnion {F : (α → Prop) → Prop} {s : α → Prop} (h : F s) :
    Incl s (UnionOf F) := fun _ hx => ⟨s, h, hx⟩

/-- Start with the empty union. Close under one chosen enlargement and
    under unions of nested subfamilies. The enlargement need not be monotone. -/
inductive Tower (jump : (α → Prop) → (α → Prop)) : (α → Prop) → Prop where
  | grow {s : α → Prop} : Tower jump s → Tower jump (jump s)
  | limit (F : (α → Prop) → Prop) :
      Nested F → (∀ s, F s → Tower jump s) → Tower jump (UnionOf F)

variable {jump : (α → Prop) → (α → Prop)}

/-- If every stage failing to contain s still lands below s after one
    jump, then every stage is below s or above its jump. -/
private theorem splitAt (inc : ∀ t, Incl t (jump t)) {s : α → Prop}
    (cut : ∀ t, Tower jump t → (¬ Incl s t) → Incl (jump t) s)
    {t : α → Prop} (ht : Tower jump t) : Incl t s ∨ Incl (jump s) t := by
  induction ht with
  | @grow t ht ih =>
    cases ih with
    | inl ts =>
      by_cases st : Incl s t
      · rw [eqIncl st ts]
        exact Or.inr (fun _ hx => hx)
      · exact Or.inl (cut t ht st)
    | inr jt => exact Or.inr (transIncl jt (inc t))
  | limit F _ _ ih =>
    by_cases big : Incl (jump s) (UnionOf F)
    · exact Or.inr big
    · apply Or.inl
      intro x hx
      let ⟨t, ft, tx⟩ := hx
      cases ih t ft with
      | inl ts => exact ts x tx
      | inr jt => exact False.elim (big (transIncl jt (intoUnion ft)))

private theorem towerCut (inc : ∀ t, Incl t (jump t)) {s : α → Prop}
    (hs : Tower jump s) :
    ∀ t, Tower jump t → (¬ Incl s t) → Incl (jump t) s := by
  induction hs with
  | @grow s _ ih =>
    intro t ht small
    cases splitAt inc ih ht with
    | inr jt => exact False.elim (small jt)
    | inl ts =>
      by_cases st : Incl s t
      · rw [eqIncl st ts]
        exact fun _ hx => hx
      · exact transIncl (ih t ht st) (inc s)
  | limit F _ _ ih =>
    intro t ht small
    have missed : ∃ s, F s ∧ ¬ Incl s t := by
      apply Classical.byContradiction
      intro noMiss
      apply small
      intro x hx
      let ⟨s, fs, sx⟩ := hx
      have st : Incl s t := Classical.byContradiction (fun h => noMiss ⟨s, fs, h⟩)
      exact st x sx
    let ⟨s, fs, miss⟩ := missed
    exact transIncl (ih s fs t ht miss) (intoUnion fs)

/-- The empty family is included in the closure hypothesis. -/
theorem existsMaximal (good : (α → Prop) → Prop)
    (closed : ∀ F, Nested F → (∀ s, F s → good s) → good (UnionOf F)) :
    ∃ s, good s ∧ ∀ t, good t → Incl s t → Incl t s := by
  apply Classical.byContradiction
  intro noMax
  have grow (s : α → Prop) : ∃ t, Incl s t ∧ (good s → good t ∧ ¬ Incl t s) := by
    by_cases gs : good s
    · apply Classical.byContradiction
      intro stuck
      apply noMax
      refine ⟨s, gs, ?_⟩
      intro t gt st
      exact Classical.byContradiction (fun no => stuck ⟨t, st, fun _ => ⟨gt, no⟩⟩)
    · exact ⟨s, fun _ h => h, fun h => False.elim (gs h)⟩
  let jump (s : α → Prop) := Classical.choose (grow s)
  have step (s : α → Prop) : Incl s (jump s) ∧ (good s → good (jump s) ∧ ¬ Incl (jump s) s) :=
    Classical.choose_spec (grow s)
  have inc (s : α → Prop) : Incl s (jump s) := (step s).1
  have valid (s : α → Prop) (hs : Tower jump s) : good s := by
    induction hs with
    | @grow t _ ih => exact ((step t).2 ih).1
    | limit F nested _ ih => exact closed F nested ih
  have nested : Nested (Tower jump) := by
    intro s t hs ht
    by_cases st : Incl s t
    · exact Or.inl st
    · exact Or.inr (transIncl (inc t) (towerCut inc hs t ht st))
  let allStages := UnionOf (Tower jump)
  have last : Tower jump allStages := Tower.limit (Tower jump) nested (fun _ h => h)
  have back : Incl (jump allStages) allStages := intoUnion (Tower.grow last)
  exact ((step allStages).2 (valid allStages last)).2 back

end Fishbone.Maximal

-- work/Fishbone/Compactness.lean
set_option autoImplicit false

namespace Fishbone.FiniteDomain

open Fishbone.Maximal
universe u v w

variable {α : Type u} {β : Type v}

theorem memLeft {x : α} {xs : List α} (ys : List α) (h : x ∈ xs) :
    x ∈ xs ++ ys := by
  induction h with
  | head _ => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

theorem memRight {x : α} (xs : List α) {ys : List α} (h : x ∈ ys) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact List.Mem.tail _ ih

theorem memMap (f : α → β) {x : α} {xs : List α} (h : x ∈ xs) :
    f x ∈ xs.map f := by
  induction h with
  | head _ => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

/-- A finite list only sees one stage of a nonempty nested union. -/
private theorem capture {F : (α → Prop) → Prop} (nested : Nested F)
    (seed : ∃ s, F s) (xs : List α) :
    ∃ s, F s ∧ ∀ x, x ∈ xs → UnionOf F x → s x := by
  induction xs with
  | nil =>
    let ⟨s, hs⟩ := seed
    exact ⟨s, hs, fun _ h => by cases h⟩
  | cons x xs ih =>
    let ⟨s, fs, tail⟩ := ih
    have nextStage : ∃ t, F t ∧ Incl s t ∧ (UnionOf F x → t x) := by
      by_cases hit : UnionOf F x
      · let ⟨t, ft, tx⟩ := hit
        cases nested s t fs ft with
        | inl st => exact ⟨t, ft, st, fun _ => tx⟩
        | inr ts => exact ⟨s, fs, fun _ h => h, fun _ => ts x tx⟩
      · exact ⟨s, fs, fun _ h => h, fun h => False.elim (hit h)⟩
    let ⟨t, ft, st, first⟩ := nextStage
    refine ⟨t, ft, ?_⟩
    intro y hy
    cases hy with
    | head => exact first
    | tail _ h => exact fun hu => st y (tail y h hu)

variable {A : Type u} {C : Type w}

private def Satisfies (ok : C → A → Prop) (cs : List C) (a : A) : Prop :=
  ∀ c, c ∈ cs → ok c a

private def Meets (M : (A → Prop) → Prop) (ps : List (A → Prop)) (a : A) : Prop :=
  ∀ p, p ∈ ps → M p → p a

/-- M consists of additional predicates on assignments. Every finite
    selection from M must remain consistent with every finite set of tests. -/
private def Viable (ok : C → A → Prop) (M : (A → Prop) → Prop) : Prop :=
  ∀ cs ps, ∃ a, Satisfies ok cs a ∧ Meets M ps a

private theorem closed (ok : C → A → Prop) (sat : ∀ cs, ∃ a, Satisfies ok cs a)
    (F : ((A → Prop) → Prop) → Prop) (nested : Nested F)
    (valid : ∀ M, F M → Viable ok M) : Viable ok (UnionOf F) := by
  intro cs ps
  by_cases seed : ∃ M, F M
  · let ⟨M, fm, cover⟩ := capture nested seed ps
    let ⟨a, ac, ap⟩ := valid M fm cs ps
    exact ⟨a, ac, fun p hp hu => ap p hp (cover p hp hu)⟩
  · let ⟨a, ac⟩ := sat cs
    refine ⟨a, ac, ?_⟩
    intro p _ hu
    let ⟨M, fm, _⟩ := hu
    exact False.elim (seed ⟨M, fm⟩)

variable {ok : C → A → Prop} {M : (A → Prop) → Prop}

/-- If p cannot be added, some finite test already excludes p. -/
private theorem obstruction (maximal : ∀ N, Viable ok N → Incl M N → Incl N M)
    (p : A → Prop) (missing : ¬ M p) :
    ∃ cs ps, ∀ a, Satisfies ok cs a → Meets M ps a → ¬ p a := by
  apply Classical.byContradiction
  intro noTest
  let N (q : A → Prop) := M q ∨ q = p
  have viable : Viable ok N := by
    intro cs ps
    apply Classical.byContradiction
    intro fail
    apply noTest
    refine ⟨cs, ps, ?_⟩
    intro a ac ap pa
    apply fail
    refine ⟨a, ac, ?_⟩
    intro q hq hn
    cases hn with
    | inl hm => exact ap q hq hm
    | inr eq =>
      rw [eq]
      exact pa
  exact missing (maximal N viable (fun _ h => Or.inl h) p (Or.inr rfl))

/-- If no value were selected, combine one obstruction per value.
    This is the only step requiring the coordinate domain to be finite. -/
private theorem pickValue {V : Type v} (valid : Viable ok M)
    (maximal : ∀ N, Viable ok N → Incl M N → Incl N M)
    (value : A → V) (finite : ∃ vs : List V, ∀ v, v ∈ vs) :
    ∃ v, M (fun a => value a = v) := by
  apply Classical.byContradiction
  intro noneChosen
  have avoid (vs : List V) : ∃ cs ps, ∀ a, Satisfies ok cs a → Meets M ps a →
      ∀ v, v ∈ vs → value a ≠ v := by
    induction vs with
    | nil => exact ⟨[], [], fun _ _ _ _ h => by cases h⟩
    | cons v vs ih =>
      let ⟨cs, ps, first⟩ := obstruction maximal (fun a => value a = v)
        (fun h => noneChosen ⟨v, h⟩)
      let ⟨ds, qs, rest⟩ := ih
      refine ⟨cs ++ ds, ps ++ qs, ?_⟩
      intro a ac ap w hw
      cases hw with
      | head =>
        exact first a (fun c h => ac c (memLeft ds h))
          (fun p h => ap p (memLeft qs h))
      | tail _ h =>
        exact rest a (fun c hc => ac c (memRight cs hc))
          (fun p hp => ap p (memRight ps hp)) w h
  let ⟨vs, cover⟩ := finite
  let ⟨cs, ps, miss⟩ := avoid vs
  let ⟨a, ac, ap⟩ := valid cs ps
  exact miss a ac ap (value a) (cover (value a)) rfl

/-- Dependent finite-domain compactness with arbitrary finite supports.
    Satisfiability of the empty list already gives a full assignment. -/
theorem compact {I : Type u} (D : I → Type v) {C : Type w}
    (ok : C → ((i : I) → D i) → Prop)
    (finite : ∀ i, ∃ vs : List (D i), ∀ v, v ∈ vs)
    (support : ∀ c, ∃ iset : List I, ∀ f g : (i : I) → D i,
      (∀ i, i ∈ iset → f i = g i) → ok c f → ok c g)
    (sat : ∀ cs : List C, ∃ f, ∀ c, c ∈ cs → ok c f) :
    ∃ f, ∀ c, ok c f := by
  let ⟨M, valid, maximal⟩ := existsMaximal (Viable ok) (closed ok sat)
  have pick (i : I) : ∃ v : D i, M (fun f => f i = v) :=
    pickValue valid maximal (fun f => f i) (finite i)
  let f (i : I) := Classical.choose (pick i)
  let E (i : I) : ((j : I) → D j) → Prop := fun a => a i = f i
  have chosen (i : I) : M (E i) := Classical.choose_spec (pick i)
  refine ⟨f, ?_⟩
  intro c
  let ⟨iset, transfer⟩ := support c
  let ⟨a, ac, ap⟩ := valid [c] (iset.map E)
  exact transfer a f (fun i hi => ap (E i) (memMap E hi) (chosen i))
    (ac c (List.Mem.head _))

end Fishbone.FiniteDomain

-- work/Fishbone/Local.lean
set_option autoImplicit false

namespace Fishbone

open Fishbone.FiniteDomain
universe u
variable {P : Type u} {O : Poset P}

def FiniteNeighborhoods (O : Poset P) : Prop :=
  ∀ x, ∃ xs : List P, ∀ y, Incomp O x y → y ∈ xs

def Allowed (O : Poset P) (x v : P) : Prop := x = v ∨ Incomp O x v

theorem Represents.allowed {r : P → P} (h : Represents O r) (x : P) :
    Allowed O x (r x) := by
  by_cases eq : x = r x
  · exact Or.inl eq
  · exact Or.inr ⟨fun le => eq (h.anti x (r x) (h.idem x).symm le),
      fun le => eq (h.anti (r x) x (h.idem x) le).symm⟩

/-- At coordinates x,y with respective values u,v. Taking y = s x
    after obtaining a simultaneous solution recovers idempotence. -/
def PairTest (O : Poset P) (x y u v : P) : Prop :=
  (u = y → v = y) ∧ (O.le u v ∨ O.le v u) ∧ (u = v → O.le x y → x = y)

theorem represents_iff_pairTest (O : Poset P) (s : P → P) :
    Represents O s ↔ ∀ x y, PairTest O x y (s x) (s y) := by
  constructor
  · intro h x y
    refine ⟨?_, h.chain x y, h.anti x y⟩
    intro eq
    rw [← eq]
    exact h.idem x
  · intro all
    exact ⟨fun x => (all x (s x)).1 rfl, fun x y => (all x y).2.1,
      fun x y => (all x y).2.2⟩

theorem listedSubtype (K : P → Prop) (xs : List P)
    (cover : ∀ x, K x → x ∈ xs) : HasListing (Subtype K) := by
  have liftList (ys : List P) :
      ∃ zs : List (Subtype K), ∀ z : Subtype K, z.val ∈ ys → z ∈ zs := by
    induction ys with
    | nil => exact ⟨[], fun _ h => by cases h⟩
    | cons y ys ih =>
      let ⟨zs, keep⟩ := ih
      by_cases ky : K y
      · refine ⟨⟨y, ky⟩ :: zs, ?_⟩
        intro z hz
        cases hz with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail _ (keep z h)
      · refine ⟨zs, ?_⟩
        intro z hz
        cases hz with
        | head => exact False.elim (ky z.property)
        | tail _ h => exact keep z h
  let ⟨zs, keep⟩ := liftList xs
  exact ⟨zs, fun z => keep z (cover z.val z.property)⟩

theorem FiniteNeighborhoods.domains (localFin : FiniteNeighborhoods O) (x : P) :
    HasListing (Subtype (Allowed O x)) := by
  let ⟨xs, cover⟩ := localFin x
  apply listedSubtype (Allowed O x) (x :: xs)
  intro y allowed
  cases allowed with
  | inl eq =>
    rw [← eq]
    exact List.Mem.head _
  | inr inc => exact List.Mem.tail _ (cover y inc)

/-- The finite solution takes values in the required domains everywhere.
    Only the named coordinates have to pass the pair tests. -/
theorem finiteSupport (O : Poset P) (xs : List P) :
    ∃ s : P → P, (∀ x, Allowed O x (s x)) ∧
      ∀ x y, x ∈ xs → y ∈ xs → PairTest O x y (s x) (s y) := by
  let K (x : P) := x ∈ xs
  let ⟨r, h⟩ := finiteRepresentatives (O.induced K) (listedSubtype K xs (fun _ hx => hx))
  let ⟨s, inside, outside⟩ := splitMap K (fun a => (r a).val) (fun a => a.val)
  refine ⟨s, ?_, ?_⟩
  · intro x
    by_cases hx : K x
    · have eq : s x = (r ⟨x, hx⟩).val := inside ⟨x, hx⟩
      rw [eq]
      cases h.allowed ⟨x, hx⟩ with
      | inl e => exact Or.inl (congrArg Subtype.val e)
      | inr inc => exact Or.inr inc
    · have eq : s x = x := outside ⟨x, hx⟩
      exact Or.inl eq.symm
  · intro x y hx hy
    let a : Subtype K := ⟨x, hx⟩
    let b : Subtype K := ⟨y, hy⟩
    have sx : s x = (r a).val := inside a
    have sy : s y = (r b).val := inside b
    rw [sx, sy]
    have pair := (represents_iff_pairTest _ _).mp h a b
    exact ⟨fun eq => congrArg Subtype.val (pair.1 (subEq eq)), pair.2.1,
      fun eq le => congrArg Subtype.val (pair.2.2 (subEq eq) le)⟩

theorem localRepresentatives (O : Poset P) (localFin : FiniteNeighborhoods O) :
    ∃ r : P → P, Represents O r := by
  let D (x : P) := Subtype (Allowed O x)
  let ok (p : P × P) (f : (x : P) → D x) :=
    PairTest O p.1 p.2 (f p.1).val (f p.2).val
  have support (p : P × P) : ∃ xs : List P, ∀ f g : (x : P) → D x,
      (∀ x, x ∈ xs → f x = g x) → ok p f → ok p g := by
    refine ⟨[p.1, p.2], ?_⟩
    intro f g agree h
    have first := agree p.1 (List.Mem.head _)
    have second := agree p.2 (List.Mem.tail _ (List.Mem.head _))
    have h' : PairTest O p.1 p.2 (f p.1).val (f p.2).val := h
    rw [first, second] at h'
    exact h'
  have sat (cs : List (P × P)) : ∃ f, ∀ p, p ∈ cs → ok p f := by
    let left := fun p : P × P => p.1
    let right := fun p : P × P => p.2
    let ⟨s, allowed, test⟩ := finiteSupport O (cs.map left ++ cs.map right)
    refine ⟨fun i => ⟨s i, allowed i⟩, ?_⟩
    intro p hp
    exact test p.1 p.2 (memLeft (cs.map right) (memMap left hp))
      (memRight (cs.map left) (memMap right hp))
  let ⟨f, hf⟩ := compact D ok localFin.domains support sat
  let s (x : P) := (f x).val
  exact ⟨s, (represents_iff_pairTest O s).mpr (fun x y => hf (x, y))⟩

theorem localSpine (O : Poset P) (localFin : FiniteNeighborhoods O) : HasSpine O :=
  (representatives_iff_spine O).mp (localRepresentatives O localFin)

end Fishbone

-- extension/Fishbone/Allocation.lean
/- An injection into arbitrary fresh admissible slots.
   This is a countable allocation lemma; no countability of the target
   or finiteness of the reserve is required. -/
set_option autoImplicit false
namespace Fishbone

universe u v

theorem chooseFresh {D : Type u} {C : Type v}
    (code : D → Nat) (separates : ∀ x y, code x = code y → x = y)
    (ok : D → C → Prop)
    (fresh : ∀ x, ∀ used : List C, ∃ c, ok x c ∧ c ∉ used) :
    ∃ e : D → C, (∀ x y, e x = e y → x = y) ∧ ∀ x, ok x (e x) := by
  have step (n : Nat) (old : List C) :
      ∃ next : List C, (∀ c, c ∈ old → c ∈ next) ∧
        (∀ x, code x = n → ∃ c, ok x c ∧ c ∉ old ∧ c ∈ next) := by
    by_cases present : ∃ x, code x = n
    · let ⟨x, hx⟩ := present
      let ⟨c, good, free⟩ := fresh x old
      refine ⟨c :: old, fun _ h => List.Mem.tail _ h, ?_⟩
      intro y hy
      have eq := separates y x (hy.trans hx.symm)
      exact ⟨c, eq.symm ▸ good, free, List.Mem.head _⟩
    · exact ⟨old, fun _ h => h, fun x hx => False.elim (present ⟨x, hx⟩)⟩
  let hist : Nat → List C :=
    Nat.rec ([] : List C) (fun n old => Classical.choose (step n old))
  have grows (n m : Nat) (le : n ≤ m) : ∀ c, c ∈ hist n → c ∈ hist m := by
    induction le with
    | refl => exact fun _ h => h
    | @step m _ ih =>
      intro c hc
      exact (Classical.choose_spec (step m (hist m))).1 c (ih c hc)
  have offered (x : D) :
      ∃ c, ok x c ∧ c ∉ hist (code x) ∧ c ∈ hist (code x + 1) :=
    (Classical.choose_spec (step (code x) (hist (code x)))).2 x rfl
  let e (x : D) := Classical.choose (offered x)
  have hit (x : D) : ok x (e x) ∧ e x ∉ hist (code x) ∧ e x ∈ hist (code x + 1) :=
    Classical.choose_spec (offered x)
  have sep (x y : D) (eq : e x = e y) : code y ≤ code x := by
    cases Nat.lt_or_ge (code x) (code y) with
    | inr ge => exact ge
    | inl lt =>
      have used := grows (code x + 1) (code y) lt (e x) (hit x).2.2
      exact False.elim ((hit y).2.1 (eq ▸ used))
  exact ⟨e, fun x y eq => separates x y (Nat.le_antisymm (sep y x eq.symm) (sep x y eq)),
    fun x => (hit x).1⟩

variable {P : Type u} {O : Poset P} {K : P → Prop}
  {r : Subtype K → Subtype K}

/-- Eligibility must hold against the entire selected row. -/
def Eligible (O : Poset P) {K : P → Prop} (r : Subtype K → Subtype K)
    (x : {x : P // ¬ K x}) (c : Subtype (Fixed r)) : Prop :=
  ∀ a, r a = c.val → Incomp O x.val a.val

/-- Extend across a countable complement, never reusing an old row.
    The supply hypothesis is on each point separately. No Hall condition
    or preselected simultaneous injection is assumed. -/
theorem insertCountable (h : Represents (O.induced K) r)
    (code : {x : P // ¬ K x} → Nat)
    (separates : ∀ x y, code x = code y → x = y)
    (reserve : Subtype K → Prop)
    (supply : ∀ x, ∀ used : List (Subtype (Fixed r)),
      ∃ c : Subtype (Fixed r), (Eligible O r x c ∧ ¬ reserve c.val) ∧ c ∉ used) :
    ∃ s : P → P, Represents O s ∧
      (∀ a : Subtype K, s a.val = (r a).val) ∧
      (∀ c : Subtype K, reserve c → ∀ z : P,
        Row s c.val z ↔ ∃ a : Subtype K, a.val = z ∧ Row r c a) ∧
      (∀ z : P, Fixed s z ↔ ∃ a : Subtype K, a.val = z ∧ Fixed r a) := by
  let ⟨e, inj, ok⟩ := chooseFresh code separates
    (fun x c => Eligible O r x c ∧ ¬ reserve c.val) supply
  let ⟨s, rep, restore⟩ := insertRows h e inj (fun x => (ok x).1)
  refine ⟨s, rep, restore.kept, ?_, restore.fixed_iff⟩
  intro c hc
  apply restore.protectedRow c
  intro x eq
  exact (ok x).2 (eq.symm ▸ hc)

theorem Represents.sameRowAllowed {r : P → P} (h : Represents O r)
    {x y : P} (same : r x = r y) : Allowed O x y := by
  by_cases eq : x = y
  · exact Or.inl eq
  · exact Or.inr ⟨fun le => eq (h.anti x y same le),
      fun le => eq (h.anti y x same.symm le).symm⟩

open Fishbone.FiniteDomain

/-- The negative cardinal bound used in the statement supplies a finite
    listing for the bounded predicate, including for an empty carrier. -/
theorem AtMost.covering {A : P → Prop} {w : Nat} (h : AtMost A w) :
    ∃ xs : List P, ∀ x, A x → x ∈ xs := by
  apply Classical.byContradiction
  intro missing
  have fresh (_ : Fin (w+1)) (xs : List P) : ∃ x, A x ∧ x ∉ xs := by
    apply Classical.byContradiction
    intro none
    apply missing
    refine ⟨xs, ?_⟩
    intro x hx
    exact Classical.byContradiction (fun no => none ⟨x, hx, no⟩)
  let ⟨e, inj, hit⟩ := chooseFresh (fun i : Fin (w+1) => i.val)
    (fun _ _ eq => Fin.eq_of_val_eq eq) (fun _ x => A x) fresh
  let ⟨i, j, ne, eq⟩ := h e hit
  exact ne (inj i j eq)

def ListedRows {P : Type u} (r : P → P) : Prop :=
  ∀ c : Subtype (Fixed r), ∃ xs : List P, ∀ a, r a = c.val → a ∈ xs

theorem Represents.listedOfWidth {r : P → P} (h : Represents O r)
    {w : Nat} (width : WidthLE O w) : ListedRows r := by
  intro c
  have anti : IsAntichain O (Row r c.val) := by
    intro x y xr yr
    exact h.anti x y (Eq.trans xr (Eq.symm yr))
  exact ((widthLE_iff O w).mp width _ anti).covering

theorem Represents.listedOfLocal {r : P → P} (h : Represents O r)
    (loc : FiniteNeighborhoods O) : ListedRows r := by
  intro c
  let ⟨xs, near⟩ := loc c.val
  refine ⟨c.val :: xs, ?_⟩
  intro a hit
  have same : r c.val = r a := (show r c.val = c.val from c.property).trans hit.symm
  cases h.sameRowAllowed same with
  | inl eq =>
    rw [eq]
    exact List.Mem.head _
  | inr inc => exact List.Mem.tail _ (near a inc)

/-- Every finite family of selected rows bans only finitely many hosts. -/
theorem coverRows {r : P → P} (finite : ListedRows r)
    (used : List (Subtype (Fixed r))) :
    ∃ seen : List P, ∀ a : P, ∀ c : Subtype (Fixed r),
      c ∈ used → r a = c.val → a ∈ seen := by
  induction used with
  | nil => exact ⟨[], fun _ _ no => by cases no⟩
  | cons c used ih =>
    let ⟨rest, cover⟩ := ih
    let ⟨xs, near⟩ := finite c
    refine ⟨xs ++ rest, ?_⟩
    intro a z mem hit
    cases mem with
    | head => exact memLeft _ (near a hit)
    | tail _ mem => exact memRight _ (cover a z mem hit)

/-- A chosen spine with finite rows extends if, for every outsider, infinitely
    many retained points have safe rows. Width suffices for this finiteness.
    Do not replace the universal row test by a representative-only test. -/
theorem extendListed (rep : Represents (O.induced K) r)
    (finite : ListedRows r)
    (code : {x : P // ¬ K x} → Nat)
    (separates : ∀ x y, code x = code y → x = y)
    (reserve : Subtype K → Prop)
    (hosts : ∀ x : {x : P // ¬ K x}, ∀ seen : List (Subtype K),
      ∃ y : Subtype K, y ∉ seen ∧
        (∀ a, r a = r y → Incomp O x.val a.val) ∧ ¬ reserve (r y)) :
    ∃ s : P → P, Represents O s ∧
      (∀ a : Subtype K, s a.val = (r a).val) ∧
      (∀ c : Subtype K, reserve c → ∀ z : P,
        Row s c.val z ↔ ∃ a : Subtype K, a.val = z ∧ Row r c a) ∧
      (∀ z : P, Fixed s z ↔ ∃ a : Subtype K, a.val = z ∧ Fixed r a) := by
  apply insertCountable rep code separates reserve
  intro x used
  let ⟨seen, cover⟩ := coverRows finite used
  let ⟨y, unseen, safe, spare⟩ := hosts x seen
  let c : Subtype (Fixed r) := ⟨r y, rep.idem y⟩
  exact ⟨c, ⟨safe, spare⟩, fun mem => unseen (cover y c mem rfl)⟩

/-- Map-independent bridge. Infinitely many potential hosts for each
    outsider, tested only on the retained order and a designated reserve.
    Every retained point equal or incomparable to the host is admissible.
    There is no requirement that different host sets be disjoint. -/
theorem fromManyHosts (O : Poset P) (K : P → Prop)
    (loc : FiniteNeighborhoods (O.induced K))
    (code : {x : P // ¬ K x} → Nat)
    (separates : ∀ x y, code x = code y → x = y)
    (reserve : Subtype K → Prop)
    (hosts : ∀ x : {x : P // ¬ K x}, ∀ seen : List (Subtype K),
      ∃ y : Subtype K, y ∉ seen ∧ ∀ a : Subtype K, Allowed (O.induced K) y a →
        Incomp O x.val a.val ∧ ¬ reserve a) :
    ∃ r : Subtype K → Subtype K, Represents (O.induced K) r ∧
      ∃ s : P → P, Represents O s ∧
        (∀ a : Subtype K, s a.val = (r a).val) ∧
        (∀ c : Subtype K, reserve c → ∀ z : P,
          Row s c.val z ↔ ∃ a : Subtype K, a.val = z ∧ Row r c a) ∧
        (∀ z : P, Fixed s z ↔ ∃ a : Subtype K, a.val = z ∧ Fixed r a) := by
  let ⟨r, rep⟩ := localRepresentatives (O.induced K) loc
  refine ⟨r, rep, extendListed rep (rep.listedOfLocal loc) code separates reserve ?_⟩
  intro x seen
  let ⟨y, unseen, safe⟩ := hosts x seen
  refine ⟨y, unseen, ?_, (safe (r y) (rep.allowed y)).2⟩
  intro a hit
  exact (safe a (rep.sameRowAllowed hit.symm)).1

theorem manyHostSpine (O : Poset P) (K : P → Prop)
    (loc : FiniteNeighborhoods (O.induced K))
    (code : {x : P // ¬ K x} → Nat)
    (separates : ∀ x y, code x = code y → x = y)
    (hosts : ∀ x : {x : P // ¬ K x}, ∀ seen : List (Subtype K),
      ∃ y : Subtype K, y ∉ seen ∧ ∀ a : Subtype K, Allowed (O.induced K) y a →
        Incomp O x.val a.val) : HasSpine O := by
  have spare (x : {x : P // ¬ K x}) (seen : List (Subtype K)) :
      ∃ y : Subtype K, y ∉ seen ∧ ∀ a : Subtype K, Allowed (O.induced K) y a →
        Incomp O x.val a.val ∧ ¬ False := by
    let ⟨y, free, safe⟩ := hosts x seen
    exact ⟨y, free, fun a h => ⟨safe a h, fun h => h⟩⟩
  let ⟨_, _, _, rep, _⟩ := fromManyHosts O K loc code separates (fun _ => False) spare
  exact rep.hasSpine

end Fishbone

-- extension/Fishbone/CleanHosts.lean
/- Removing the row eligibility assumption in the locally finite case. -/
set_option autoImplicit false
namespace Fishbone
open FiniteDomain
universe u
variable {P : Type u} {O : Poset P} {K : P → Prop}

theorem FiniteNeighborhoods.dual (loc : FiniteNeighborhoods O) :
    FiniteNeighborhoods O.dual := by
  intro x
  let ⟨xs, cover⟩ := loc x
  exact ⟨xs, fun y hy => cover y ⟨hy.2, hy.1⟩⟩

/-- Closed incomparability neighborhood of a finite set is finite. -/
theorem FiniteNeighborhoods.close (loc : FiniteNeighborhoods O) (xs : List P) :
    ∃ ys : List P, ∀ x, x ∈ xs → ∀ y, Allowed O x y → y ∈ ys := by
  induction xs with
  | nil => exact ⟨[], fun _ h => by cases h⟩
  | cons x xs ih =>
    let ⟨left, cover⟩ := loc x
    let ⟨right, rest⟩ := ih
    refine ⟨(x :: left) ++ right, ?_⟩
    intro z hz y good
    cases hz with
    | head =>
      apply memLeft
      cases good with
      | inl eq =>
        rw [← eq]
        exact List.Mem.head _
      | inr inc => exact List.Mem.tail _ (cover _ inc)
    | tail _ h => exact memRight _ (rest z h y good)

/-- Upper obstruction pairs (y,a) have x incomparable to y and x ≤ a,
    with y incomparable to a. All such y lie in a finite set whenever
    the retained order is locally finite. Compare a second y' to y. -/
theorem fewUpperBad (O : Poset P) (K : P → Prop)
    (loc : FiniteNeighborhoods (O.induced K)) (x : P) :
    ∃ avoid : List (Subtype K), ∀ y a : Subtype K,
      Incomp O x y.val → Incomp O y.val a.val → O.le x a.val → y ∈ avoid := by
  by_cases existsBad : ∃ y a : Subtype K,
      Incomp O x y.val ∧ Incomp O y.val a.val ∧ O.le x a.val
  · let ⟨y, a, xy, ya, xa⟩ := existsBad
    let ⟨yu, cy⟩ := loc y
    let ⟨au, ca⟩ := loc a
    let ⟨two, ctwo⟩ := loc.close yu
    refine ⟨yu ++ (au ++ two), ?_⟩
    intro z b xz zb xb
    by_cases yz : O.le y.val z.val
    · have az : Incomp O a.val z.val :=
        ⟨fun ah => xz.1 (O.trans xa ah), fun za => ya.1 (O.trans yz za)⟩
      exact memRight _ (memLeft _ (ca _ az))
    by_cases zy : O.le z.val y.val
    · have yb : Incomp O y.val b.val :=
        ⟨fun hb => zb.1 (O.trans zy hb), fun by' => xy.1 (O.trans xb by')⟩
      exact memRight _ (memRight _ (ctwo b (cy _ yb) z (Or.inr ⟨zb.2, zb.1⟩)))
    exact memLeft _ (cy z ⟨yz, zy⟩)
  · exact ⟨[], fun y a xy ya xa => False.elim (existsBad ⟨y, a, xy, ya, xa⟩)⟩

/-- Outside finitely many exceptions, every retained neighbor of x is
    admissible for x *regardless* of which row it lands in. -/
theorem safeOutsideFinite (O : Poset P) (K : P → Prop)
    (loc : FiniteNeighborhoods (O.induced K)) (x : P) (reserve : List (Subtype K)) :
    ∃ avoid : List (Subtype K), ∀ y : Subtype K, y ∉ avoid →
      Incomp O x y.val → ∀ a : Subtype K, Allowed (O.induced K) y a →
        Incomp O x a.val ∧ a ∉ reserve := by
  let ⟨up, upper⟩ := fewUpperBad O K loc x
  let ⟨down, lower⟩ := fewUpperBad O.dual K loc.dual x
  let ⟨near, ban⟩ := loc.close reserve
  refine ⟨up ++ (down ++ near), ?_⟩
  intro y hy xy a ok
  constructor
  · cases ok with
    | inl eq => exact eq ▸ xy
    | inr inc =>
      refine ⟨fun xa => hy (memLeft _ (upper y a xy inc xa)), ?_⟩
      intro ax
      exact hy (memRight _ (memLeft _ (lower y a ⟨xy.2,xy.1⟩ ⟨inc.2,inc.1⟩ ax)))
  · intro ha
    apply hy
    apply memRight
    apply memRight
    apply ban a ha y
    cases ok with
    | inl eq => exact Or.inl eq.symm
    | inr inc => exact Or.inr ⟨inc.2,inc.1⟩

/-- No compatible-host or row hypothesis is needed beyond infinitely many
    retained incomparability neighbors per excluded point. The given
    reserve can be any finite list of retained points. -/
theorem countableExtension (O : Poset P) (K : P → Prop)
    (loc : FiniteNeighborhoods (O.induced K))
    (code : {x : P // ¬ K x} → Nat)
    (separates : ∀ x y, code x = code y → x = y)
    (reserve : List (Subtype K))
    (many : ∀ x : {x : P // ¬ K x}, ∀ seen : List (Subtype K),
      ∃ y : Subtype K, y ∉ seen ∧ Incomp O x.val y.val) :
    ∃ r : Subtype K → Subtype K, Represents (O.induced K) r ∧
      ∃ s : P → P, Represents O s ∧
        (∀ a : Subtype K, s a.val = (r a).val) ∧
        (∀ c : Subtype K, c ∈ reserve → ∀ z : P,
          Row s c.val z ↔ ∃ a : Subtype K, a.val = z ∧ Row r c a) ∧
        (∀ z : P, Fixed s z ↔ ∃ a : Subtype K, a.val = z ∧ Fixed r a) := by
  apply fromManyHosts O K loc code separates (fun a => a ∈ reserve)
  intro x seen
  let ⟨avoid, safe⟩ := safeOutsideFinite O K loc x.val reserve
  let ⟨y, free, xy⟩ := many x (seen ++ avoid)
  exact ⟨y, fun h => free (memLeft _ h), safe y (fun h => free (memRight _ h)) xy⟩

theorem countableExtensionSpine (O : Poset P) (K : P → Prop)
    (loc : FiniteNeighborhoods (O.induced K))
    (code : {x : P // ¬ K x} → Nat)
    (separates : ∀ x y, code x = code y → x = y)
    (many : ∀ x : {x : P // ¬ K x}, ∀ seen : List (Subtype K),
      ∃ y : Subtype K, y ∉ seen ∧ Incomp O x.val y.val) :
    HasSpine O := by
  let ⟨_, _, _, rep, _⟩ := countableExtension O K loc code separates [] many
  exact rep.hasSpine

end Fishbone

-- cardinal/Fishbone/Ranks.lean
/- Choice-based allocation at arbitrary scale. -/
set_option autoImplicit false
namespace Fishbone
open Maximal
universe u v w
variable {D : Type u} {C : Type v} {L : Type w}

/-- Each node can have any subset of D as its set of branch indices. -/
inductive IndexTree (D : Type u) : Type (u+1) where
  | node (s : D → Prop) (f : Subtype s → IndexTree D) : IndexTree D

inductive Child : IndexTree D → IndexTree D → Prop where
  | down (s : D → Prop) (f : Subtype s → IndexTree D) (x : Subtype s) :
      Child (f x) (IndexTree.node s f)

theorem childWF (D : Type u) : WellFounded (Child (D := D)) := by
  constructor
  intro t
  induction t with
  | node s f ih =>
    apply Acc.intro
    intro x h
    cases h with
    | down _ _ i => exact ih i

def Separates (f : D → C) : Prop := ∀ x y, f x = f y → x = y

def Ranks (R : D → D → Prop) : Prop :=
  WellFounded R ∧ ∀ x y, x ≠ y → R x y ∨ R y x

/-- Pull back child order from a maximal partially defined map.
    A new point always has room at the top: attach all existing trees as
    immediate children of a single new node. No well-order axiom is used. -/
theorem existsRanks (D : Type u) : ∃ R : D → D → Prop, Ranks R := by
  let ok (a b : D × IndexTree D) :=
    (a.1 = b.1 → a.2 = b.2) ∧
      (a.1 ≠ b.1 → Child a.2 b.2 ∨ Child b.2 a.2)
  let valid (s : D × IndexTree D → Prop) := ∀ a b, s a → s b → ok a b
  have closed (F : (D × IndexTree D → Prop) → Prop)
      (nested : Nested F) (all : ∀ s, F s → valid s) : valid (UnionOf F) := by
    intro a b ha hb
    let ⟨s, fs, sa⟩ := ha
    let ⟨t, ft, tb⟩ := hb
    cases nested s t fs ft with
    | inl st => exact all t ft a b (st _ sa) tb
    | inr ts => exact all s fs a b sa (ts _ tb)
  let ⟨s, good, maximal⟩ := existsMaximal valid closed
  let present (x : D) := ∃ t, s (x, t)
  let f (x : Subtype present) := Classical.choose x.property
  have hit (x : Subtype present) : s (x.val, f x) := Classical.choose_spec x.property
  let last := IndexTree.node present f
  have below (a : D × IndexTree D) (ha : s a) : Child a.2 last := by
    let i : Subtype present := ⟨a.1, a.2, ha⟩
    have eq : a.2 = f i := (good _ _ ha (hit i)).1 rfl
    rw [eq]
    exact Child.down present f i
  have total (x : D) : present x := by
    apply Classical.byContradiction
    intro missing
    let t (a : D × IndexTree D) := s a ∨ a = (x, last)
    have no (a : D × IndexTree D) (ha : s a) : a.1 ≠ x := by
      intro eq
      exact missing ⟨a.2, eq ▸ ha⟩
    have trial : valid t := by
      intro a b ha hb
      cases ha with
      | inl sa =>
        cases hb with
        | inl sb => exact good _ _ sa sb
        | inr eq =>
          rw [eq]
          exact ⟨fun same => False.elim (no a sa same), fun _ => Or.inl (below a sa)⟩
      | inr eq =>
        rw [eq]
        cases hb with
        | inl sb =>
          exact ⟨fun same => False.elim (no b sb same.symm), fun _ => Or.inr (below b sb)⟩
        | inr same =>
          rw [same]
          exact ⟨fun _ => rfl, fun ne => False.elim (ne rfl)⟩
    exact missing ⟨last, maximal t trial (fun _ h => Or.inl h) _ (Or.inr rfl)⟩
  let g (x : D) := f ⟨x, total x⟩
  exact ⟨InvImage Child g, InvImage.wf g (childWF D),
    fun x y ne => (good _ _ (hit ⟨x, total x⟩) (hit ⟨y, total y⟩)).2 ne⟩

/-- Take a least witness by well-founded induction, with no prior
    assumption that R is a transitive relation. -/
theorem firstWitness {R : D → D → Prop} (wf : WellFounded R)
    (p : D → Prop) (some : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, R y x → ¬ p y := by
  let ⟨x, hx⟩ := some
  refine wf.induction (C := fun x => p x → ∃ z, p z ∧ ∀ y, R y z → ¬ p y) x ?_ hx
  intro z ih hz
  by_cases earlier : ∃ y, R y z ∧ p y
  · let ⟨y, ry, py⟩ := earlier
    exact ih y ry py
  · exact ⟨z, hz, fun y ry py => earlier ⟨y, ry, py⟩⟩

def Fits (A : Type u) (B : Type v) : Prop := ∃ f : A → B, Separates f

def SmallSegments (R : D → D → Prop) : Prop :=
  ∀ x, ¬ Fits D {y : D // R y x}

/-- If some proper preceding segment accommodates D, use the first one,
    pulling its ranks back along the injection into that segment. Otherwise
    the original order already has only small preceding segments. -/
theorem initialRanks (D : Type u) :
    ∃ R : D → D → Prop, Ranks R ∧ SmallSegments R := by
  let ⟨R, wf, total⟩ := existsRanks D
  let large (x : D) := Fits D {y : D // R y x}
  by_cases shrinks : ∃ x, large x
  · let ⟨x, ⟨f, inj⟩, first⟩ := firstWitness wf large shrinks
    let rank (y : D) : D := (f y).val
    have unique : Separates rank := fun a b eq => inj _ _ (subEq eq)
    refine ⟨InvImage R rank, ⟨InvImage.wf rank wf,
      fun a b ne => total _ _ (fun eq => ne (unique a b eq))⟩, ?_⟩
    intro a big
    let ⟨g, inject⟩ := big
    apply first (rank a) (f a).property
    refine ⟨fun y => ⟨rank (g y).val, (g y).property⟩, ?_⟩
    intro y z eq
    have same := congrArg Subtype.val eq
    exact inject _ _ (subEq (unique _ _ same))
  · exact ⟨R, ⟨wf, total⟩, fun x big => shrinks ⟨x, big⟩⟩

/-- An injection D → the good slots is incompatible with exhausting all
    good slots using only the jobs before x. The previous assignment can
    be any function whatsoever, even a noninjective one. -/
theorem freeAt {R : D → D → Prop} (small : SmallSegments R)
    (x : D) (ok : C → Prop)
    (supply : ∃ f : D → C, Separates f ∧ ∀ d, ok (f d))
    (old : ∀ y, R y x → C) :
    ∃ c, ok c ∧ ∀ y (h : R y x), c ≠ old y h := by
  let ⟨f, inj, hit⟩ := supply
  apply Classical.byContradiction
  intro fail
  have existsPre (d : D) : ∃ y : {y : D // R y x}, f d = old y.val y.property := by
    apply Classical.byContradiction
    intro none
    exact fail ⟨f d, hit d, fun y h eq => none ⟨⟨y, h⟩, eq⟩⟩
  let g (d : D) := Classical.choose (existsPre d)
  have eq (d : D) : f d = old (g d).val (g d).property :=
    Classical.choose_spec (existsPre d)
  apply small x
  refine ⟨g, ?_⟩
  intro a b ab
  apply inj
  exact (eq a).trans ((congrArg (fun y : {y : D // R y x} => old y.val y.property) ab).trans
    (eq b).symm)

/-- Simultaneous choice with no collisions. Each job individually has
    at least as many available slots as there are jobs; no relation between
    the sets of slots is assumed. Works for singular cardinals as stated. -/
theorem chooseWide (ok : D → C → Prop)
    (supply : ∀ x, ∃ f : D → C, Separates f ∧ ∀ d, ok x (f d)) :
    ∃ e : D → C, Separates e ∧ ∀ x, ok x (e x) := by
  let ⟨R, ⟨wf, total⟩, small⟩ := initialRanks D
  let step (x : D) (old : ∀ y, R y x → C) :=
    Classical.choose (freeAt small x (ok x) (supply x) old)
  let e := wf.fix (C := fun _ => C) step
  have spec (x : D) : ok x (e x) ∧ ∀ y, R y x → e x ≠ e y := by
    have eq : e x = step x (fun y _ => e y) := wf.fix_eq step x
    have provided := Classical.choose_spec (freeAt small x (ok x) (supply x) (fun y _ => e y))
    exact ⟨eq.symm ▸ provided.1, fun y h same => provided.2 y h (eq.symm.trans same)⟩
  refine ⟨e, ?_, fun x => (spec x).1⟩
  intro x y same
  apply Classical.byContradiction
  intro ne
  cases total x y ne with
  | inl xy => exact (spec y).2 x xy same.symm
  | inr yx => exact (spec x).2 y yx same


def Wide (L : Type w) (good : C → Prop) : Prop :=
  ∃ f : L → C, Separates f ∧ ∀ d, good (f d)

theorem chooseScaled (ok : D → C → Prop) (jobs : Fits D L)
    (supply : ∀ x, Wide L (ok x)) :
    ∃ e : D → C, Separates e ∧ ∀ x, ok x (e x) := by
  let ⟨g, sep⟩ := jobs
  apply chooseWide ok
  intro x
  let ⟨f, inj, hit⟩ := supply x
  exact ⟨fun d => f (g d), fun a b same => sep a b (inj _ _ same), fun d => hit (g d)⟩

theorem Fits.trans {D : Type u} {L : Type v} {C : Type w} (first : Fits D L)
    (second : Fits L C) : Fits D C := by
  let ⟨f, inj⟩ := first
  let ⟨g, one⟩ := second
  exact ⟨fun x => g (f x), fun a b eq => inj _ _ (one _ _ eq)⟩

theorem Fits.restrict (first : Fits D C) (p : D → Prop) : Fits (Subtype p) C :=
  Fits.trans (show Fits (Subtype p) D from ⟨Subtype.val, fun _ _ h => subEq h⟩) first


/-- Greedy cardinal comparison. Failure to inject the job set into C
    forces C to inject into a proper preceding segment of the job set. -/
theorem fitsOrPredecessor {R : D → D → Prop} (ranks : Ranks R)
    (C : Type v) : Fits D C ∨ ∃ x, Fits C {y : D // R y x} := by
  by_cases earlier : ∃ x, Fits C {y : D // R y x}
  · exact Or.inr earlier
  apply Or.inl
  have fresh (x : D) (old : ∀ y, R y x → C) :
      ∃ c : C, ∀ y (h : R y x), c ≠ old y h := by
    apply Classical.byContradiction
    intro fail
    have hit (c : C) : ∃ y : {y : D // R y x}, c = old y.val y.property := by
      apply Classical.byContradiction
      intro miss
      exact fail ⟨c, fun y h eq => miss ⟨⟨y,h⟩,eq⟩⟩
    let f (c : C) := Classical.choose (hit c)
    have back (c : C) : c = old (f c).val (f c).property := Classical.choose_spec (hit c)
    apply earlier
    refine ⟨x, f, ?_⟩
    intro a b eq
    exact (back a).trans ((congrArg (fun y : {y : D // R y x} => old y.val y.property) eq).trans
      (back b).symm)
  let step (x : D) (old : ∀ y, R y x → C) := Classical.choose (fresh x old)
  let e := ranks.1.fix (C := fun _ => C) step
  have differs (x y : D) (le : R y x) : e x ≠ e y := by
    have eq : e x = step x (fun y _ => e y) := ranks.1.fix_eq step x
    intro same
    exact Classical.choose_spec (fresh x (fun y _ => e y)) y le (eq.symm.trans same)
  refine ⟨e, ?_⟩
  intro a b eq
  apply Classical.byContradiction
  intro ne
  cases ranks.2 a b ne with
  | inl ab => exact differs b a ab eq.symm
  | inr ba => exact differs a b ba eq

theorem Fits.total (D : Type u) (C : Type v) : Fits D C ∨ Fits C D := by
  let ⟨_, ranks⟩ := existsRanks D
  cases fitsOrPredecessor ranks C with
  | inl dc => exact Or.inl dc
  | inr pre =>
    let ⟨_, f, inj⟩ := pre
    exact Or.inr ⟨fun a => (f a).val, fun _ _ eq => inj _ _ (subEq eq)⟩

theorem Ranks.restrict {R : D → D → Prop} (ranks : Ranks R) (p : D → Prop) :
    Ranks (InvImage R (fun a : Subtype p => a.val)) :=
  ⟨InvImage.wf _ ranks.1, fun _ _ ne => ranks.2 _ _ (fun eq => ne (subEq eq))⟩

/-- No appeal to cardinal or ordinal libraries. If a property of types
    holds somewhere then it holds for some type of least cardinality in
    the same universe. -/
theorem leastSize (bad : Type u → Prop) (some : ∃ D, bad D) :
    ∃ D, bad D ∧ ∀ C : Type u, Fits C D → (¬ Fits D C) → ¬ bad C := by
  let ⟨D, initial⟩ := some
  let ⟨R, ranks⟩ := existsRanks D
  let early (x : D) := ∃ C, bad C ∧ Fits C {y : D // R y x}
  by_cases any : ∃ x, early x
  · let ⟨x, ⟨A, ha, place⟩, first⟩ := firstWitness ranks.1 early any
    refine ⟨A, ha, ?_⟩
    intro C _ small hc
    cases fitsOrPredecessor (ranks.restrict (fun y => R y x)) C with
    | inl fits => exact small (place.trans fits)
    | inr within =>
      let ⟨z, f, inj⟩ := within
      apply first z.val z.property
      refine ⟨C, hc, fun c => ⟨(f c).val.val, (f c).property⟩, ?_⟩
      intro a b eq
      have same := congrArg Subtype.val eq
      exact inj _ _ (subEq (subEq same))
  · refine ⟨D, initial, ?_⟩
    intro C _ small hc
    cases fitsOrPredecessor ranks C with
    | inl fits => exact small fits
    | inr within =>
      let ⟨x, fit⟩ := within
      exact any ⟨x, C, hc, fit⟩

theorem Ranks.prod {R : D → D → Prop} {S : C → C → Prop}
    (left : Ranks R) (right : Ranks S) : Ranks (Prod.Lex R S) := by
  refine ⟨(Prod.lex ⟨R,left.1⟩ ⟨S,right.1⟩).wf, ?_⟩
  intro x y ne
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      by_cases eq : a = c
      · subst c
        have bd : b ≠ d := fun same => ne (congrArg (fun t => (a,t)) same)
        cases right.2 b d bd with
        | inl lt => exact Or.inl (Prod.Lex.right a lt)
        | inr gt => exact Or.inr (Prod.Lex.right a gt)
      · cases left.2 a c eq with
        | inl lt => exact Or.inl (Prod.Lex.left b d lt)
        | inr gt => exact Or.inr (Prod.Lex.left d b gt)

end Fishbone

-- cardinal/Fishbone/CardinalSquare.lean
/- Infinite cardinal arithmetic for simultaneous reservation requests. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {D : Type u} {C : Type v} {L : Type w}

theorem pairEq {a b : D × C} (fst : a.1 = b.1) (snd : a.2 = b.2) : a = b := by
  cases a with
  | mk u v =>
    cases b with
    | mk x y =>
      have first : u = x := fst
      have second : v = y := snd
      rw [first,second]

theorem Fits.square (fit : Fits D C) : Fits (D × D) (C × C) := by
  let ⟨f, inj⟩ := fit
  refine ⟨fun p => (f p.1, f p.2), ?_⟩
  intro p q same
  have both := Prod.mk.inj same
  exact pairEq (inj _ _ both.1) (inj _ _ both.2)

theorem natSquare : Fits (Nat × Nat) Nat := by
  let start : Nat → Nat := Nat.rec 0 (fun n r => r + n + 1)
  have mono (a b : Nat) (le : a ≤ b) : start a ≤ start b := by
    induction le with
    | refl => exact Nat.le_refl _
    | @step n _ ih =>
      exact Nat.le_trans ih (Nat.le_succ_of_le (Nat.le_add_right _ n))
  let level (x : Nat × Nat) := x.1 + x.2
  let enc (x : Nat × Nat) := start (level x) + x.1
  have bound (x y : Nat × Nat) (eq : enc x = enc y) : level y ≤ level x := by
    cases Nat.lt_or_ge (level x) (level y) with
    | inr ge => exact ge
    | inl lt =>
      have endRow : enc x < start (level x + 1) :=
        Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.le_add_right _ x.2) _)
      have next : start (level x + 1) ≤ enc y := Nat.le_trans
        (mono _ _ lt) (Nat.le_add_right _ y.1)
      exact False.elim (Nat.ne_of_lt (Nat.lt_of_lt_of_le endRow next) eq)
  refine ⟨enc, ?_⟩
  intro a b eq
  have same := Nat.le_antisymm (bound b a eq.symm) (bound a b eq)
  have sum : start (level a) + a.1 = start (level b) + b.1 := eq
  rw [same] at sum
  have fst := Nat.add_left_cancel sum
  have row : a.1 + a.2 = b.1 + b.2 := same
  rw [fst] at row
  exact pairEq fst (Nat.add_left_cancel row)

theorem missPoint (inf : Fits Nat D) (x : D) :
    ∃ g : D → D, Separates g ∧ ∀ a, g a ≠ x := by
  have through : ∃ f : Nat → D, Separates f ∧ ∃ k, f k = x := by
    let ⟨f, sep⟩ := inf
    by_cases includes : ∃ k, f k = x
    · exact ⟨f, sep, includes⟩
    let g : Nat → D := fun n => Nat.casesOn n x (fun m => f m)
    refine ⟨g, ?_, 0, rfl⟩
    intro i j same
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ n => exact False.elim (includes ⟨n,same.symm⟩)
    | succ m =>
      cases j with
      | zero => exact False.elim (includes ⟨m,same⟩)
      | succ n => exact congrArg Nat.succ (sep m n same)
  let ⟨f, inj, k, fk⟩ := through
  let move (n : Nat) := f (n + (k+1))
  have step (a : D) : ∃ b, (∀ n, f n = a → b = move n) ∧
      ((¬ ∃ n, f n = a) → b = a) := by
    by_cases hit : ∃ n, f n = a
    · let ⟨n, hn⟩ := hit
      exact ⟨move n, fun m hm => congrArg move (inj n m (hn.trans hm.symm)),
        fun no => False.elim (no ⟨n,hn⟩)⟩
    · exact ⟨a, fun n h => False.elim (hit ⟨n,h⟩), fun _ => rfl⟩
  let g (a : D) := Classical.choose (step a)
  have spec (a : D) : (∀ n, f n = a → g a = move n) ∧
      ((¬ ∃ n, f n = a) → g a = a) := Classical.choose_spec (step a)
  have back (a b : D) (eq : g a = g b) (hit : ∃ n, f n = a) : a = b := by
    let ⟨n, na⟩ := hit
    have moved : move n = g b := ((spec a).1 n na).symm.trans eq
    by_cases yes : ∃ m, f m = b
    · let ⟨m, mb⟩ := yes
      have same := inj (n+(k+1)) (m+(k+1)) (moved.trans ((spec b).1 m mb))
      exact na.symm.trans ((congrArg f (Nat.add_right_cancel same)).trans mb)
    · exact False.elim (yes ⟨n+(k+1), moved.trans ((spec b).2 yes)⟩)
  refine ⟨g, ?_, ?_⟩
  · intro a b eq
    by_cases ha : ∃ n, f n = a
    · exact back a b eq ha
    by_cases hb : ∃ m, f m = b
    · exact (back b a eq.symm hb).symm
    exact ((spec a).2 ha).symm.trans (eq.trans ((spec b).2 hb))
  · intro a eq
    by_cases ha : ∃ n, f n = a
    · let ⟨n, na⟩ := ha
      have bad := inj k (n+(k+1)) (fk.trans (eq.symm.trans ((spec a).1 n na)))
      exact Nat.ne_of_lt (Nat.lt_of_succ_le (Nat.le_add_left (k+1) n)) bad
    · exact ha ⟨k, fk.trans (eq.symm.trans ((spec a).2 ha))⟩


/-- A well-founded orientation of every pair is automatically transitive. -/
theorem Ranks.trans {R : D → D → Prop} (ranks : Ranks R)
    {a b c : D} (ab : R a b) (bc : R b c) : R a c := by
  have two (x : D) : ∀ y, R x y → R y x → False := by
    apply ranks.1.induction x
    intro u ih v uv vu
    exact ih v vu u vu uv
  have three (x : D) : ∀ y z, R x y → R y z → R z x → False := by
    apply ranks.1.induction x
    intro u ih v w uv vw wu
    exact ih w wu u v wu uv vw
  have ne : a ≠ c := fun eq => two a b ab (eq.symm ▸ bc)
  cases ranks.2 a c ne with
  | inl ac => exact ac
  | inr ca => exact False.elim (three a b c ab bc ca)

def BelowOrAt (R : D → D → Prop) (a b : D) := a = b ∨ R a b

theorem Ranks.maxBounds {R : D → D → Prop} (ranks : Ranks R) :
    ∃ top : D × D → D, ∀ p, BelowOrAt R p.1 (top p) ∧ BelowOrAt R p.2 (top p) := by
  have bound (p : D × D) : ∃ m, BelowOrAt R p.1 m ∧ BelowOrAt R p.2 m := by
    by_cases eq : p.1 = p.2
    · exact ⟨p.2, Or.inl eq, Or.inl rfl⟩
    cases ranks.2 _ _ eq with
    | inl lt => exact ⟨p.2, Or.inr lt, Or.inl rfl⟩
    | inr gt => exact ⟨p.1, Or.inl rfl, Or.inr gt⟩
  exact ⟨fun p => Classical.choose (bound p), fun p => Classical.choose_spec (bound p)⟩

theorem Ranks.weakTrans {R : D → D → Prop} (ranks : Ranks R) {a b c : D}
    (ab : BelowOrAt R a b) (bc : BelowOrAt R b c) : BelowOrAt R a c := by
  cases ab with
  | inl eq => exact eq.symm ▸ bc
  | inr lt =>
    cases bc with
    | inl eq => exact Or.inr (eq ▸ lt)
    | inr gt => exact Or.inr (ranks.trans lt gt)

theorem Fits.sourcePull {f : C → D} (sep : Separates f)
    {R : D → D → Prop} (ranks : Ranks R) : Ranks (InvImage R f) :=
  ⟨InvImage.wf f ranks.1, fun x y ne => ranks.2 _ _ (fun eq => ne (sep x y eq))⟩

theorem smallThrough {R : D → D → Prop} (small : SmallSegments R) (inf : Fits Nat D)
    (z : D) : ¬ Fits D {y : D // BelowOrAt R y z} := by
  intro fit
  let ⟨g, inj, miss⟩ := missPoint (inf.trans fit) ⟨z, Or.inl rfl⟩
  have earlier (y : {y : D // BelowOrAt R y z}) : R (g y).val z := by
    cases (g y).property with
    | inl eq => exact False.elim (miss y (subEq eq))
    | inr lt => exact lt
  apply small z
  apply fit.trans
  refine ⟨fun y => ⟨(g y).val, earlier y⟩, ?_⟩
  intro a b eq
  have same := congrArg Subtype.val eq
  exact inj _ _ (subEq same)


/-- Order pairs by the greater entry, then by the two entries. If the
    square is too large, a bounded square already accommodates D. -/
theorem boundedSquare {R : D → D → Prop} (ranks : Ranks R)
    (big : ¬ Fits (D × D) D) :
    ∃ z : D, Fits D ({x : D // BelowOrAt R x z} × {x : D // BelowOrAt R x z}) := by
  let ⟨top, spec⟩ := ranks.maxBounds
  let key (p : D × D) := (top p, p)
  have one : Separates key := fun _ _ eq => (Prod.mk.inj eq).2
  let T := InvImage (Prod.Lex R (Prod.Lex R R)) key
  have tr : Ranks T := Fits.sourcePull one (ranks.prod (ranks.prod ranks))
  cases fitsOrPredecessor tr D with
  | inl fits => exact False.elim (big fits)
  | inr pre =>
    let ⟨p, fit⟩ := pre
    refine ⟨top p, fit.trans ?_⟩
    let A := {q : D × D // T q p}
    have below (a : A) : BelowOrAt R (top a.val) (top p) := by
      have aux {u v : D} {i j : D × D}
          (lt : Prod.Lex R (Prod.Lex R R) (u,i) (v,j)) : BelowOrAt R u v := by
        cases lt with
        | left _ _ h => exact Or.inr h
        | right _ _ => exact Or.inl rfl
      exact aux a.property
    let first (a : A) : {x : D // BelowOrAt R x (top p)} :=
      ⟨a.val.1, ranks.weakTrans (spec a.val).1 (below a)⟩
    let second (a : A) : {x : D // BelowOrAt R x (top p)} :=
      ⟨a.val.2, ranks.weakTrans (spec a.val).2 (below a)⟩
    refine ⟨fun a => (first a,second a), ?_⟩
    intro a b eq
    have both := Prod.mk.inj eq
    exact subEq (pairEq (congrArg Subtype.val both.1) (congrArg Subtype.val both.2))

/-- The square of any infinite type injects into it. The least failing
    cardinal would have to embed in the square of a smaller initial segment.
    Countable-or-smaller segments are handled by explicit diagonal coding. -/
theorem infiniteSquare (inf : Fits Nat D) : Fits (D × D) D := by
  apply Classical.byContradiction
  intro fails
  let bad (X : Type u) := Fits Nat X ∧ ¬ Fits (X × X) X
  let ⟨A, ⟨omega, big⟩, minimal⟩ := leastSize bad ⟨D,inf,fails⟩
  let ⟨R, ranks, small⟩ := initialRanks A
  let ⟨z, into⟩ := boundedSquare ranks big
  let S := {x : A // BelowOrAt R x z}
  have smaller : ¬ Fits A S := smallThrough small omega z
  cases Fits.total S Nat with
  | inl countable =>
    have count : Fits A Nat := into.trans (countable.square.trans natSquare)
    exact big (count.square.trans (natSquare.trans omega))
  | inr large =>
    have inc : Fits S A := ⟨Subtype.val, fun _ _ h => subEq h⟩
    exact minimal S inc smaller ⟨large, fun sq => smaller (into.trans sq)⟩

/-- Simultaneous copies for reservations cost no additional cardinality.
    No bound on the index set of all ambient cuts is used. -/
theorem fitsAllJobs (inf : Fits Nat L) (points : Fits D L) (requests : Fits C L) :
    Fits (Sum D (C × L)) L := by
  let ⟨f, inj⟩ := points
  let ⟨g, one⟩ := requests
  let ⟨pair, separate⟩ := infiniteSquare inf
  let ⟨num, numerals⟩ := inf
  let key : Sum D (C × L) → L × L
    | .inl x => (num 0, f x)
    | .inr p => (num 1, pair (g p.1,p.2))
  have zeroOne : num 0 ≠ num 1 := fun eq => Nat.noConfusion (numerals _ _ eq)
  have unique : Separates key := by
    intro x y eq
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (inj _ _ (Prod.mk.inj eq).2)
      | inr b => exact False.elim (zeroOne (Prod.mk.inj eq).1)
    | inr p =>
      cases y with
      | inl b => exact False.elim (zeroOne (Prod.mk.inj eq.symm).1)
      | inr q =>
        have hit : pair (g p.1,p.2) = pair (g q.1,q.2) := (Prod.mk.inj eq).2
        have both := Prod.mk.inj (separate _ _ hit)
        exact congrArg Sum.inr (pairEq (one _ _ both.1) both.2)
  exact ⟨fun x => pair (key x), fun _ _ h => unique _ _ (separate _ _ h)⟩

end Fishbone

-- cardinal/Fishbone/ScaleInsertion.lean
/- Whole-row insertion, with simultaneous requests for reserved rows. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {P : Type u} {B : Type v} {L : Type w}
  {O : Poset P} {K : P → Prop} {r : Subtype K → Subtype K}

def JobFits (O : Poset P) {K : P → Prop} (r : Subtype K → Subtype K)
    (keep : B → Subtype (Fixed r) → Prop) :
    Sum {x : P // ¬ K x} B → Subtype (Fixed r) → Prop
  | .inl x => Eligible O r x
  | .inr b => keep b

/-- Schedule insertion and reservation requests in one enumeration.
    Every marked row is preserved as an actual subset of P. -/
theorem insertWide (rep : Represents (O.induced K) r)
    (keep : B → Subtype (Fixed r) → Prop)
    (jobs : Fits (Sum {x : P // ¬ K x} B) L)
    (supply : ∀ x, Wide L (Eligible O r x))
    (spares : ∀ b, Wide L (keep b)) :
    ∃ s : P → P, Represents O s ∧
      (∀ a : Subtype K, s a.val = (r a).val) ∧
      (∀ z : P, Fixed s z ↔ ∃ a : Subtype K, a.val = z ∧ Fixed r a) ∧
      ∃ q : B → Subtype (Fixed r), Separates q ∧ ∀ b : B, keep b (q b) ∧
        ∀ z : P, Row s (q b).val.val z ↔
          ∃ a : Subtype K, a.val = z ∧ Row r (q b).val a := by
  have tasks (j : Sum {x : P // ¬ K x} B) : Wide L (JobFits O r keep j) := by
    cases j with
    | inl x => exact supply x
    | inr b => exact spares b
  let ⟨e, sep, hit⟩ := chooseScaled (JobFits O r keep) jobs tasks
  let g (x : {x : P // ¬ K x}) := e (.inl x)
  have one : Separates g := fun a b eq => Sum.inl.inj (sep _ _ eq)
  let ⟨s, ok, restore⟩ := insertRows rep g one (fun x => hit (.inl x))
  refine ⟨s, ok, restore.kept, restore.fixed_iff, fun b => e (.inr b),
    fun a b eq => Sum.inr.inj (sep _ _ eq), ?_⟩
  intro b
  refine ⟨hit (.inr b), restore.protectedRow (e (.inr b)).val ?_⟩
  intro x eq
  have impossible : Sum.inl x = Sum.inr b := sep _ _ (subEq eq)
  cases impossible

/-- A supply is counted by distinct fixed points whose *whole* fibers
    satisfy the requested property, not by individual visible hosts. -/
def Whole {P : Type u} (s : P → P) (good : P → Prop)
    (c : Subtype (Fixed s)) : Prop :=
  ∀ a, s a = c.val → good a

/-- Each b simultaneously gets an entire scale's worth of whole rows.
    The old representative chain is unchanged. -/
theorem reserveScale (rep : Represents (O.induced K) r)
    (keep : B → P → Prop)
    (jobs : Fits (Sum {x : P // ¬ K x} (B × L)) L)
    (supply : ∀ x, Wide L (Eligible O r x))
    (spares : ∀ b, Wide L (Whole r (fun a => keep b a.val))) :
    ∃ s : P → P, Represents O s ∧
      (∀ a : Subtype K, s a.val = (r a).val) ∧
      (∀ z : P, Fixed s z ↔ ∃ a : Subtype K, a.val = z ∧ Fixed r a) ∧
      (∀ b, Wide L (Whole s (keep b))) := by
  let wish (j : B × L) := Whole r (fun a => keep j.1 a.val)
  let ⟨s, ok, stays, fixed, q, inj, hit⟩ :=
    insertWide rep wish jobs supply (fun j => spares j.1)
  refine ⟨s, ok, stays, fixed, ?_⟩
  intro b
  let out (d : L) : Subtype (Fixed s) :=
    ⟨(q (b,d)).val.val, (fixed _).mpr ⟨(q (b,d)).val, rfl, (q (b,d)).property⟩⟩
  refine ⟨out, ?_, ?_⟩
  · intro d e eq
    have same := congrArg Subtype.val eq
    exact (Prod.mk.inj (inj (b,d) (b,e) (subEq (subEq same)))).2
  · intro d z eq
    let ⟨a, az, row⟩ := ((hit (b,d)).2 z).mp eq
    exact az ▸ (hit (b,d)).1 a row

/-- A failed cut gives a whole supply of admissible rows. -/
theorem eligibleFromCut {x : {x : P // ¬ K x}} (cut : P → Prop)
    (down : ∀ a b, O.le a b → cut b → cut a)
    (outside : ¬ cut x.val) (fails : ¬ ∀ z, cut z → O.le z x.val)
    (rows : ∀ z, cut z → Wide L (Whole r (fun a => cut a.val ∧ O.le z a.val))) :
    Wide L (Eligible O r x) := by
  have witness : ∃ z, cut z ∧ ¬ O.le z x.val := by
    apply Classical.byContradiction
    intro none
    exact fails (fun z hz => Classical.byContradiction (fun bad => none ⟨z,hz,bad⟩))
  let ⟨z, inside, nzx⟩ := witness
  let ⟨f, inj, hit⟩ := rows z inside
  refine ⟨f, inj, ?_⟩
  intro i a row
  let ⟨ha, za⟩ := hit i a row
  exact ⟨fun xa => outside (down _ _ xa ha), fun ax => nzx (O.trans za ax)⟩


universe i

/-- Insertion at any infinite scale. All selected cuts can be used for
    insertions; only the explicit list of protected lower bounds B must
    fit the scale. In particular, there is no cardinal bound on I.

    This is the conclusion of the insertion step conditional on the
    whole-row supply from Lemma 2. The proof does not assume regularity,
    an initial ordinal, or a prescribed matching of jobs to rows. -/
theorem restoreAtCuts {I : Type i} (rep : Represents (O.induced K) r)
    (infinite : Fits Nat L)
    (points : Fits {x : P // ¬ K x} L)
    (requests : Fits B L)
    (cut : I → P → Prop)
    (down : ∀ i a b, O.le a b → cut i b → cut i a)
    (removed : ∀ x : {x : P // ¬ K x},
      ∃ i, ¬ cut i x.val ∧ ¬ ∀ z, cut i z → O.le z x.val)
    (rows : ∀ i z, cut i z →
      Wide L (Whole r (fun a => cut i a.val ∧ O.le z a.val)))
    (marks : B → I) (floor : B → P)
    (inside : ∀ b, cut (marks b) (floor b)) :
    ∃ s : P → P, Represents O s ∧
      (∀ a : Subtype K, s a.val = (r a).val) ∧
      (∀ z : P, Fixed s z ↔ ∃ a : Subtype K, a.val = z ∧ Fixed r a) ∧
      (∀ b, Wide L (Whole s (fun a => cut (marks b) a ∧ O.le (floor b) a))) := by
  refine reserveScale rep (fun b a => cut (marks b) a ∧ O.le (floor b) a)
    (fitsAllJobs infinite points requests) ?_ (fun b => rows _ _ (inside b))
  intro x
  let ⟨j, outside, failed⟩ := removed x
  exact eligibleFromCut (cut j) (down j) outside failed (rows j)

/-- Same theorem for up-sets. No second allocation proof is required. -/
theorem restoreAtDualCuts {I : Type i} (rep : Represents (O.induced K) r)
    (infinite : Fits Nat L)
    (points : Fits {x : P // ¬ K x} L)
    (requests : Fits B L)
    (cut : I → P → Prop)
    (up : ∀ i a b, O.le b a → cut i b → cut i a)
    (removed : ∀ x : {x : P // ¬ K x},
      ∃ i, ¬ cut i x.val ∧ ¬ ∀ z, cut i z → O.le x.val z)
    (rows : ∀ i z, cut i z →
      Wide L (Whole r (fun a => cut i a.val ∧ O.le a.val z)))
    (marks : B → I) (ceiling : B → P)
    (inside : ∀ b, cut (marks b) (ceiling b)) :
    ∃ s : P → P, Represents O s ∧
      (∀ a : Subtype K, s a.val = (r a).val) ∧
      (∀ z : P, Fixed s z ↔ ∃ a : Subtype K, a.val = z ∧ Fixed r a) ∧
      (∀ b, Wide L (Whole s (fun a => cut (marks b) a ∧ O.le a (ceiling b)))) := by
  let ⟨s, good, all⟩ := restoreAtCuts (O := O.dual) rep.dual infinite points requests
    cut up removed rows marks ceiling inside
  exact ⟨s, good.dual, all⟩

end Fishbone

-- color/Fishbone/FiniteColors.lean
/- Finite colors and their elementary pigeonhole lemma. -/
set_option autoImplicit false
namespace Fishbone
open FiniteDomain
universe u
variable {P : Type u} {n : Nat}

def firstFin (n : Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩

def prependFin (a : P) (f : Fin n → P) : Fin (n+1) → P
  | ⟨0,_⟩ => a
  | ⟨k+1,h⟩ => f ⟨k, Nat.lt_of_succ_lt_succ h⟩

theorem splitFin (i : Fin (n+1)) : i = firstFin n ∨ ∃ j : Fin n, i = j.succ := by
  cases i with
  | mk k h =>
    cases k with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨⟨k, Nat.lt_of_succ_lt_succ h⟩, rfl⟩

theorem finListing (n : Nat) : HasListing (Fin n) := by
  induction n with
  | zero => exact ⟨[], fun i => Fin.elim0 i⟩
  | succ n ih =>
    let ⟨xs, all⟩ := ih
    refine ⟨firstFin n :: xs.map Fin.succ, ?_⟩
    intro i
    cases splitFin i with
    | inl eq =>
      rw [eq]
      exact List.Mem.head _
    | inr some =>
      let ⟨j, eq⟩ := some
      rw [eq]
      exact List.Mem.tail _ (memMap _ (all j))

/-- A finite listing contains no injective copy of the natural numbers.
    For an occupied head, skip all indices up to and including its index. -/
theorem noListedInjection (xs : List P) (f : Nat → P)
    (one : ∀ i j, f i = f j → i = j) (hit : ∀ i, f i ∈ xs) : False := by
  induction xs generalizing f with
  | nil => cases hit 0
  | cons a xs ih =>
    by_cases head : ∃ k, f k = a
    · let ⟨k, h⟩ := head
      refine ih (fun n => f (n+(k+1))) (fun _ _ eq => Nat.add_right_cancel (one _ _ eq)) ?_
      intro i
      have ne : f (i+(k+1)) ≠ a := by
        intro eq
        exact Nat.ne_of_lt (Nat.lt_of_succ_le (Nat.le_add_left (k+1) i))
          (one k _ (h.trans eq.symm))
      have tail (x : P) (mem : x ∈ a::xs) (diff : x ≠ a) : x ∈ xs := by
        cases mem with
        | head => exact False.elim (diff rfl)
        | tail _ h => exact h
      exact tail _ (hit _) ne
    · apply ih f one
      intro i
      have away (x : P) (mem : x ∈ a::xs) (diff : x ≠ a) : x ∈ xs := by
        cases mem with
        | head => exact False.elim (diff rfl)
        | tail _ h => exact h
      exact away _ (hit i) (fun eq => head ⟨i,eq⟩)

/-- An omitted color creates an infinite orbit with no repeated color. -/
theorem ontoListed (finite : HasListing P) (f : P → P)
    (one : ∀ i j, f i = f j → i = j) : ∀ x, ∃ i, f i = x := by
  intro x
  apply Classical.byContradiction
  intro missed
  let g : Nat → P := Nat.rec x (fun _ y => f y)
  have unique (n m : Nat) (eq : g n = g m) : n = m := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => rfl
      | succ m => exact False.elim (missed ⟨g m,eq.symm⟩)
    | succ n ih =>
      cases m with
      | zero => exact False.elim (missed ⟨g n,eq⟩)
      | succ m => exact congrArg Nat.succ (ih m (one (g n) (g m) eq))
  let ⟨xs, cover⟩ := finite
  exact noListedInjection xs g unique (fun i => cover _)

theorem smallerCover {x : P} {xs : List P} (mem : x ∈ xs) :
    ∃ ys : List P, ys.length < xs.length ∧ ∀ z, z ∈ xs → z ≠ x → z ∈ ys := by
  induction mem with
  | head xs =>
    refine ⟨xs, Nat.lt_succ_self _, ?_⟩
    intro z h ne
    cases h with
    | head => exact False.elim (ne rfl)
    | tail _ hz => exact hz
  | tail a _ ih =>
    let ⟨ys, lt, rest⟩ := ih
    refine ⟨a :: ys, Nat.succ_lt_succ lt, ?_⟩
    intro z h ne
    cases h with
    | head => exact List.Mem.head _
    | tail _ hz => exact List.Mem.tail _ (rest z hz ne)

end Fishbone

-- color/Fishbone/Dilworth.lean
/- The split-antichain proof of finite Dilworth, including empty sets. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P : Type u} {O : Poset P} {n : Nat} {S : P → Prop}
section
variable {A : Fin n → P}

def CoversByChains (O : Poset P) (S : P → Prop) (n : Nat) : Prop :=
  ∃ C : Fin n → P → Prop, (∀ i, IsChain O (C i)) ∧ ∀ x, S x → ∃ i, C i x

def Fence (O : Poset P) (S : P → Prop) (A : Fin n → P) : Prop :=
  (∀ i, S (A i)) ∧ ∀ i j, O.le (A i) (A j) → i = j

def Thin (O : Poset P) (S : P → Prop) (n : Nat) : Prop :=
  ¬ ∃ A : Fin (n+1) → P, Fence O S A

def LowerSide (O : Poset P) (S : P → Prop) (A : Fin n → P) (x : P) : Prop :=
  S x ∧ ∃ i, O.le x (A i)

theorem Thin.sub {T : P → Prop} (thin : Thin O S n) (sub : ∀ x, T x → S x) :
    Thin O T n := by
  intro bad
  let ⟨a, inside, anti⟩ := bad
  exact thin ⟨a, fun i => sub _ (inside i), anti⟩

theorem Fence.dual (h : Fence O S A) : Fence O.dual S A :=
  ⟨h.1, fun i j le => (h.2 j i le).symm⟩

theorem Fence.add (h : Fence O S A) (x : P) (sx : S x)
    (inc : ∀ i, Incomp O x (A i)) : Fence O S (prependFin x A) := by
  constructor
  · intro i
    cases splitFin i with
    | inl eq =>
      rw [eq]
      exact sx
    | inr some =>
      let ⟨k, eq⟩ := some
      rw [eq]
      exact h.1 k
  · intro i j le
    cases splitFin i with
    | inl eq =>
      rw [eq] at le
      cases splitFin j with
      | inl same => exact eq.trans same.symm
      | inr some =>
        let ⟨k, equal⟩ := some
        rw [equal] at le
        exact False.elim ((inc k).1 le)
    | inr some =>
      let ⟨k, eq⟩ := some
      rw [eq] at le
      cases splitFin j with
      | inl same =>
        rw [same] at le
        exact False.elim ((inc k).2 le)
      | inr some =>
        let ⟨d, same⟩ := some
        rw [same] at le
        exact eq.trans ((congrArg Fin.succ (h.2 k d le)).trans same.symm)

theorem Fence.covers (h : Fence O S A) (thin : Thin O S n) (x : P) (sx : S x) :
    LowerSide O S A x ∨ LowerSide O.dual S A x := by
  apply Classical.byContradiction
  intro neither
  apply thin
  refine ⟨prependFin x A, h.add x sx ?_⟩
  intro i
  exact ⟨fun le => neither (Or.inl ⟨sx,i,le⟩), fun le => neither (Or.inr ⟨sx,i,le⟩)⟩

/-- Every color must be used exactly once by a full fence. Consequently
    we may index the coloring by fence vertices and trim its lower side. -/
theorem Fence.align (h : Fence O S A) (paint : CoversByChains O (LowerSide O S A) n) :
    ∃ L : Fin n → P → Prop, (∀ i, IsChain O (L i)) ∧
      (∀ i x, L i x → O.le x (A i)) ∧
      (∀ x, LowerSide O S A x → ∃ i, L i x) := by
  let ⟨C, chain, cover⟩ := paint
  have marked (i : Fin n) := cover (A i) ⟨h.1 i,i,O.refl _⟩
  let f (i : Fin n) := Classical.choose (marked i)
  have hit (i : Fin n) : C (f i) (A i) := Classical.choose_spec (marked i)
  have unique (i j : Fin n) (eq : f i = f j) : i = j := by
    cases chain (f i) (A i) (A j) (hit i) (eq.symm ▸ hit j) with
    | inl le => exact h.2 _ _ le
    | inr ge => exact (h.2 _ _ ge).symm
  refine ⟨fun i x => C (f i) x ∧ O.le x (A i),
    fun i x y hx hy => chain (f i) x y hx.1 hy.1, fun _ _ hx => hx.2, ?_⟩
  intro x hx
  let ⟨c, cx⟩ := cover x hx
  let ⟨i, fi⟩ := ontoListed (finListing n) f unique c
  have ci : C (f i) x := fi.symm ▸ cx
  refine ⟨i, ci, ?_⟩
  cases chain _ _ _ ci (hit i) with
  | inl le => exact le
  | inr ge =>
    let ⟨j, le⟩ := hx.2
    have eq := h.2 i j (O.trans ge le)
    exact eq.symm ▸ le

theorem CoversByChains.dual (paint : CoversByChains O S n) :
    CoversByChains O.dual S n := by
  let ⟨C, chain, cover⟩ := paint
  exact ⟨C, fun i x y hx hy => chain i y x hy hx, cover⟩

theorem Fence.glue (h : Fence O S A) (thin : Thin O S n)
    (lo : CoversByChains O (LowerSide O S A) n)
    (hi : CoversByChains O (LowerSide O.dual S A) n) : CoversByChains O S n := by
  let ⟨L, lc, ends, left⟩ := h.align lo
  let ⟨H, hc, starts, right⟩ := h.dual.align hi.dual
  refine ⟨fun i x => L i x ∨ H i x, ?_, ?_⟩
  · intro i x y hx hy
    cases hx with
    | inl low =>
      cases hy with
      | inl low' => exact lc i x y low low'
      | inr high => exact Or.inl (O.trans (ends i x low) (starts i y high))
    | inr high =>
      cases hy with
      | inl low => exact Or.inr (O.trans (ends i y low) (starts i x high))
      | inr high' => exact hc i y x high' high
  · intro x sx
    cases h.covers thin x sx with
    | inl side =>
      let ⟨i, h⟩ := left x side
      exact ⟨i, Or.inl h⟩
    | inr side =>
      let ⟨i, h⟩ := right x side
      exact ⟨i, Or.inr h⟩


end

/-- Start with a point of S and climb a finite covering list. Its maximal
    extension need not be a greatest point or comparable to every element. -/
theorem pickMaximal (O : Poset P) (S : P → Prop) (xs : List P)
    (a : P) (sa : S a) :
    ∃ y, S y ∧ O.le a y ∧ ∀ z, z ∈ xs → S z → O.le y z → z = y := by
  induction xs with
  | nil => exact ⟨a, sa, O.refl _, fun _ h => by cases h⟩
  | cons b xs ih =>
    let ⟨m, sm, am, max⟩ := ih
    by_cases grow : S b ∧ O.le m b
    · refine ⟨b, grow.1, O.trans am grow.2, ?_⟩
      intro z hz sz bz
      cases hz with
      | head => rfl
      | tail _ h =>
        have zm := max z h sz (O.trans grow.2 bz)
        exact O.antisymm (zm.symm ▸ grow.2) bz
    · refine ⟨m, sm, am, ?_⟩
      intro z hz sz mz
      cases hz with
      | head => exact False.elim (grow ⟨sz,mz⟩)
      | tail _ h => exact max z h sz mz

/-- Removing a comparable minimal/maximal pair permits one fewer color
    when no full fence divides the problem into two proper subproblems.
    Here x is minimal and y is maximal (not necessarily global extrema). -/
theorem thinExceptEnds (O : Poset P) (S : P → Prop) (n : Nat)
    (x y : P) (sx : S x) (sy : S y)
    (lo : ∀ a, S a → O.le a x → a = x)
    (hi : ∀ a, S a → O.le y a → a = y)
    (nosplit : ¬ ∃ A : Fin (n+1) → P, Fence O S A ∧
      (∃ a, S a ∧ ¬ LowerSide O S A a) ∧ (∃ a, S a ∧ ¬ LowerSide O.dual S A a)) :
    Thin O (fun z => S z ∧ z ≠ x ∧ z ≠ y) n := by
  intro bad
  let ⟨A, hit, anti⟩ := bad
  apply nosplit
  refine ⟨A, ⟨fun i => (hit i).1, anti⟩, ⟨y, sy, ?_⟩, ⟨x, sx, ?_⟩⟩
  · intro side
    let ⟨i, lt⟩ := side.2
    exact (hit i).2.2 (hi _ (hit i).1 lt)
  · intro side
    let ⟨i, lt⟩ := side.2
    exact (hit i).2.1 (lo _ (hit i).1 lt)

theorem paintPair (x y : P) (le : O.le x y)
    (rest : CoversByChains O (fun z => S z ∧ z ≠ x ∧ z ≠ y) n) :
    CoversByChains O S (n+1) := by
  let ⟨C, chain, all⟩ := rest
  let ends (z : P) := z = x ∨ z = y
  have ordered : IsChain O ends := by
    intro a b ha hb
    cases ha with
    | inl ax =>
      rw [ax]
      cases hb with
      | inl bx =>
        rw [bx]
        exact Or.inl (O.refl _)
      | inr by' =>
        rw [by']
        exact Or.inl le
    | inr ay =>
      rw [ay]
      cases hb with
      | inl bx =>
        rw [bx]
        exact Or.inr le
      | inr by' =>
        rw [by']
        exact Or.inl (O.refl _)
  refine ⟨prependFin ends C, ?_, ?_⟩
  · intro i
    cases splitFin i with
    | inl eq =>
      rw [eq]
      exact ordered
    | inr some =>
      let ⟨j, eq⟩ := some
      rw [eq]
      exact chain j
  · intro z sz
    by_cases zx : z = x
    · exact ⟨firstFin n, show ends z from Or.inl zx⟩
    by_cases zy : z = y
    · exact ⟨firstFin n, show ends z from Or.inr zy⟩
    let ⟨i, hit⟩ := all z ⟨sz,zx,zy⟩
    exact ⟨i.succ,hit⟩

theorem finiteDilworth (O : Poset P) (n : Nat) :
    ∀ (S : P → Prop) (xs : List P), (∀ x, S x → x ∈ xs) → Thin O S n →
      CoversByChains O S n := by
  induction n with
  | zero =>
    intro S _ _ thin
    refine ⟨fun _ _ => False, fun _ _ _ h => False.elim h, ?_⟩
    intro x sx
    have no : Fence O S (fun _ : Fin 1 => x) := by
      refine ⟨fun _ => sx, ?_⟩
      intro i j _
      have unique (k : Fin 1) : k = firstFin 0 := by
        cases splitFin k with
        | inl eq => exact eq
        | inr some =>
          let ⟨d, _⟩ := some
          exact Fin.elim0 d
      exact (unique i).trans (unique j).symm
    exact False.elim (thin ⟨_, no⟩)
  | succ n outer =>
    have recStep (k : Nat) :
        ∀ (S : P → Prop) (xs : List P), xs.length = k →
          (∀ x, S x → x ∈ xs) → Thin O S (n+1) → CoversByChains O S (n+1) := by
      refine Nat.lt_wfRel.wf.induction (C := fun m => ∀ (T : P → Prop) (ys : List P),
        ys.length = m → (∀ x, T x → x ∈ ys) → Thin O T (n+1) → CoversByChains O T (n+1)) k ?_
      intro k inner
      intro S xs size all thin
      have smaller (T : P → Prop) (sub : ∀ z, T z → S z)
          (miss : ∃ z, S z ∧ ¬ T z) : CoversByChains O T (n+1) := by
        let ⟨z, sz, out⟩ := miss
        let ⟨ys, lt, keep⟩ := smallerCover (all z sz)
        apply inner ys.length (size ▸ lt) T ys rfl _ (thin.sub sub)
        intro x tx
        exact keep _ (all _ (sub _ tx)) (fun eq => out (eq ▸ tx))
      by_cases split : ∃ A : Fin (n+1) → P, Fence O S A ∧
          (∃ a, S a ∧ ¬ LowerSide O S A a) ∧ (∃ a, S a ∧ ¬ LowerSide O.dual S A a)
      · let ⟨A, h, low, high⟩ := split
        exact h.glue thin (smaller _ (fun _ t => t.1) low) (smaller _ (fun _ t => t.1) high)
      by_cases any : ∃ a, S a
      · let ⟨a, sa⟩ := any
        let ⟨x, sx, _, min⟩ := pickMaximal O.dual S xs a sa
        let ⟨y, sy, xy, max⟩ := pickMaximal O S xs x sx
        have less := thinExceptEnds O S n x y sx sy
          (fun t h => min t (all t h) h) (fun t h => max t (all t h) h) split
        exact paintPair x y xy (outer _ xs (fun t h => all t h.1) less)
      · exact ⟨fun _ _ => False, fun _ _ _ h => False.elim h,
          fun x h => False.elim (any ⟨x,h⟩)⟩
    intro S xs
    exact recStep xs.length S xs rfl


open FiniteDomain

def Colors (O : Poset P) (f : P → Fin n) : Prop :=
  ∀ x y, f x = f y → O.le x y ∨ O.le y x

theorem WidthLE.thin (width : WidthLE O n) (S : P → Prop) : Thin O S n := by
  intro bad
  let ⟨A, _, anti⟩ := bad
  let ⟨i, j, ne, le⟩ := width A
  exact ne (anti _ _ le)

/-- Use a total function even on empty supports, including the width-zero
    case. Only coordinates in the supplied list have to be correct. -/
theorem WidthLE.finiteColors (width : WidthLE O n) (xs : List P) :
    ∃ f : P → Fin n, ∀ x y, x ∈ xs → y ∈ xs → f x = f y → O.le x y ∨ O.le y x := by
  let S (x : P) := x ∈ xs
  let ⟨C, chain, cover⟩ := finiteDilworth O n S xs (fun _ h => h) (width.thin S)
  have defaultAt (x : P) : ∃ _ : Fin n, True := by
    cases n with
    | zero => exact False.elim ((widthZero_iff O).mp width x)
    | succ n => exact ⟨firstFin n,True.intro⟩
  have possible (x : P) : ∃ i, S x → C i x := by
    by_cases sx : S x
    · let ⟨i, hit⟩ := cover x sx
      exact ⟨i, fun _ => hit⟩
    · let ⟨i, _⟩ := defaultAt x
      exact ⟨i, fun h => False.elim (sx h)⟩
  let f (x : P) := Classical.choose (possible x)
  have chosen (x : P) : S x → C (f x) x := Classical.choose_spec (possible x)
  refine ⟨f, ?_⟩
  intro x y sx sy same
  exact chain (f x) x y (chosen x sx) (same.symm ▸ chosen y sy)

/-- Dilworth at arbitrary cardinality and uniformly finite width.
    All compactness hypotheses are discharged in the proof. -/
theorem WidthLE.colors (width : WidthLE O n) : ∃ f : P → Fin n, Colors O f := by
  let ok (p : P × P) (f : P → Fin n) :=
    f p.1 = f p.2 → O.le p.1 p.2 ∨ O.le p.2 p.1
  have support (p : P × P) : ∃ xs : List P, ∀ f g : P → Fin n,
      (∀ x, x ∈ xs → f x = g x) → ok p f → ok p g := by
    refine ⟨[p.1,p.2], ?_⟩
    intro f g agree test same
    exact test ((agree p.1 (List.Mem.head _)).trans
      (same.trans (agree p.2 (List.Mem.tail _ (List.Mem.head _))).symm))
  have sat (ps : List (P × P)) : ∃ f, ∀ p, p ∈ ps → ok p f := by
    let left := fun p : P × P => p.1
    let right := fun p : P × P => p.2
    let ⟨f, hit⟩ := width.finiteColors (ps.map left ++ ps.map right)
    refine ⟨f, ?_⟩
    intro p mem
    exact hit p.1 p.2 (memLeft (ps.map right) (memMap left mem))
      (memRight (ps.map left) (memMap right mem))
  let ⟨f, good⟩ := compact (fun _ : P => Fin n) ok (fun _ => finListing n) support sat
  exact ⟨f, fun x y => good (x,y)⟩

theorem finiteCollision (f : Fin (n+1) → Fin n) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  apply Classical.byContradiction
  intro none
  have one (i j : Fin (n+1)) (eq : f i = f j) : i = j :=
    Classical.byContradiction (fun ne => none ⟨i,j,ne,eq⟩)
  let g (i : Fin n) := f i.succ
  have inject (i j : Fin n) (eq : g i = g j) : i = j :=
    Fin.eq_of_val_eq (Nat.succ.inj (congrArg Fin.val (one i.succ j.succ eq)))
  let ⟨k, same⟩ := ontoListed (finListing n) g inject (f (firstFin n))
  have impossible : Nat.succ k.val = 0 := congrArg Fin.val (one k.succ (firstFin n) same)
  exact Nat.noConfusion impossible

theorem Colors.width {f : P → Fin n} (paint : Colors O f) : WidthLE O n := by
  intro A
  let ⟨i, j, ne, same⟩ := finiteCollision (fun k => f (A k))
  cases paint _ _ same with
  | inl lo => exact ⟨i,j,ne,lo⟩
  | inr hi => exact ⟨j,i,fun eq => ne eq.symm,hi⟩

theorem width_iff_colors (O : Poset P) (n : Nat) :
    WidthLE O n ↔ ∃ f : P → Fin n, Colors O f := by
  refine ⟨WidthLE.colors, ?_⟩
  intro given
  let ⟨_,paint⟩ := given
  exact paint.width

end Fishbone

-- color/Fishbone/LinearExtension.lean
/- A linear extension by the first difference of the two principal ideals. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P : Type u} {O : Poset P} {R : P → P → Prop}

def LeftOf (O : Poset P) (R : P → P → Prop) (x y : P) : Prop :=
  ∃ i, (¬ O.le i x) ∧ O.le i y ∧ ∀ j, R j i → (O.le j x ↔ O.le j y)

theorem leftAsym (ranks : Ranks R) {x y : P}
    (xy : LeftOf O R x y) (yx : LeftOf O R y x) : False := by
  let ⟨i, ix, iy, first⟩ := xy
  let ⟨j, jy, jx, second⟩ := yx
  have ne : i ≠ j := fun eq => ix (eq.symm ▸ jx)
  cases ranks.2 i j ne with
  | inl lt => exact ix ((second i lt).mp iy)
  | inr gt => exact jy ((first j gt).mp jx)

theorem leftTrans (ranks : Ranks R) {x y z : P}
    (xy : LeftOf O R x y) (yz : LeftOf O R y z) : LeftOf O R x z := by
  let ⟨i, ix, iy, first⟩ := xy
  let ⟨j, jy, jz, second⟩ := yz
  have ne : i ≠ j := fun eq => jy (eq ▸ iy)
  cases ranks.2 i j ne with
  | inl lt => exact ⟨i, ix, (second i lt).mp iy,
      fun k ki => (first k ki).trans (second k (ranks.trans ki lt))⟩
  | inr gt => exact ⟨j, fun jx => jy ((first j gt).mp jx), jz,
      fun k kj => (first k (ranks.trans kj gt)).trans (second k kj)⟩

theorem leftTotal (O : Poset P) (ranks : Ranks R) {x y : P} (ne : x ≠ y) :
    LeftOf O R x y ∨ LeftOf O R y x := by
  let diff (i : P) := ¬ (O.le i x ↔ O.le i y)
  have some : ∃ i, diff i := by
    apply Classical.byContradiction
    intro miss
    have same (i : P) : O.le i x ↔ O.le i y :=
      Classical.byContradiction (fun no => miss ⟨i,no⟩)
    exact ne (O.antisymm ((same x).mp (O.refl _)) ((same y).mpr (O.refl _)))
  let ⟨i, different, before⟩ := firstWitness ranks.1 diff some
  have same (j : P) (lt : R j i) : O.le j x ↔ O.le j y :=
    Classical.byContradiction (before j lt)
  by_cases ix : O.le i x
  · exact Or.inr ⟨i, fun iy => different ⟨fun _ => iy, fun _ => ix⟩, ix,
      fun j lt => (same j lt).symm⟩
  · refine Or.inl ⟨i, ix, ?_, same⟩
    exact Classical.byContradiction (fun no =>
      different ⟨fun h => False.elim (ix h), fun h => False.elim (no h)⟩)

/-- Every partial order has a linear extension; no countability assumption. -/
theorem linearExtension (O : Poset P) :
    ∃ T : Poset P, (∀ x y, O.le x y → T.le x y) ∧
      (∀ x y, T.le x y ∨ T.le y x) := by
  let ⟨R, ranks⟩ := existsRanks P
  let rel (x y : P) := x = y ∨ LeftOf O R x y
  have trans {x y z : P} (xy : rel x y) (yz : rel y z) : rel x z := by
    cases xy with
    | inl eq => exact eq.symm ▸ yz
    | inr lt =>
      cases yz with
      | inl eq => exact Or.inr (eq ▸ lt)
      | inr gt => exact Or.inr (leftTrans ranks lt gt)
  have anti {x y : P} (xy : rel x y) (yx : rel y x) : x = y := by
    cases xy with
    | inl eq => exact eq
    | inr lt =>
      cases yx with
      | inl eq => exact eq.symm
      | inr gt => exact False.elim (leftAsym ranks lt gt)
  let T : Poset P := ⟨rel, fun _ => Or.inl rfl, trans, anti⟩
  have total (x y : P) : rel x y ∨ rel y x := by
    by_cases eq : x = y
    · exact Or.inl (Or.inl eq)
    cases leftTotal O ranks eq with
    | inl lt => exact Or.inl (Or.inr lt)
    | inr gt => exact Or.inr (Or.inr gt)
  refine ⟨T, ?_, total⟩
  intro x y le
  cases total x y with
  | inl good => exact good
  | inr back =>
    cases back with
    | inl eq => exact Or.inl eq.symm
    | inr lt =>
      let ⟨_, no, yes, _⟩ := lt
      exact False.elim (no (O.trans yes le))

end Fishbone

-- inner/Fishbone/Partitions.lean
/- Scale arithmetic for finite partitions. No regularity is assumed. -/
set_option autoImplicit false
namespace Fishbone
open FiniteDomain
universe u v w
variable {P : Type u} {C : Type v} {L : Type w}

theorem Fits.listedOfNoNat (none : ¬ Fits Nat P) : HasListing P := by
  apply Classical.byContradiction
  intro miss
  have free (_ : Nat) (xs : List P) : ∃ x : P, True ∧ x ∉ xs := by
    apply Classical.byContradiction
    intro full
    exact miss ⟨xs, fun x => Classical.byContradiction (fun out => full ⟨x,True.intro,out⟩)⟩
  let ⟨f, inj, _⟩ := chooseFresh (fun n => n) (fun _ _ eq => eq) (fun _ _ => True) free
  exact none ⟨f,inj⟩

theorem HasListing.sum (first : HasListing P) (second : HasListing C) :
    HasListing (Sum P C) := by
  let ⟨xs, left⟩ := first
  let ⟨ys, right⟩ := second
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr, ?_⟩
  intro z
  cases z with
  | inl x => exact memLeft _ (memMap _ (left x))
  | inr y => exact memRight _ (memMap _ (right y))

theorem Fits.sumInto (inf : Fits Nat L) (a : Fits P L) (b : Fits C L) :
    Fits (Sum P C) L := by
  let ⟨g, one⟩ := fitsAllJobs inf a b
  let ⟨f, _⟩ := inf
  let h : Sum P C → Sum P (C × L)
    | .inl x => .inl x
    | .inr y => .inr (y,f 0)
  refine ⟨fun z => g (h z), ?_⟩
  intro x y eq
  have same : h x = h y := one _ _ eq
  cases x with
  | inl p =>
    cases y with
    | inl q => exact congrArg Sum.inl (Sum.inl.inj same)
    | inr q => cases same
  | inr p =>
    cases y with
    | inl q => cases same
    | inr q => exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj same)).1

/-- A finite partition into two small pieces stays small even at a
    singular scale; no countable-union principle is used. -/
theorem Fits.sumSplit (inf : Fits Nat L) (all : Fits L (Sum P C)) :
    Fits L P ∨ Fits L C := by
  have large : Fits Nat P ∨ Fits Nat C := by
    apply Classical.byContradiction
    intro neither
    let ⟨xs, cover⟩ := HasListing.sum
      (Fits.listedOfNoNat (fun fit : Fits Nat P => neither (Or.inl fit)))
      (Fits.listedOfNoNat (fun fit : Fits Nat C => neither (Or.inr fit)))
    let ⟨f, one⟩ := inf.trans all
    exact noListedInjection xs f one (fun _ => cover _)
  cases Fits.total P C with
  | inl pc =>
    have big : Fits Nat C := Or.elim large (fun a => a.trans pc) (fun a => a)
    exact Or.inr (all.trans (Fits.sumInto big pc ⟨fun x => x, fun _ _ eq => eq⟩))
  | inr cp =>
    have big : Fits Nat P := Or.elim large (fun a => a) (fun a => a.trans cp)
    exact Or.inl (all.trans (Fits.sumInto big ⟨fun x => x, fun _ _ eq => eq⟩ cp))

theorem Wide.iffFits {S : P → Prop} : Wide L S ↔ Fits L (Subtype S) := by
  constructor
  · intro many
    let ⟨f, inj, hit⟩ := many
    refine ⟨fun a => ⟨f a,hit a⟩, ?_⟩
    intro a b eq
    have same := congrArg Subtype.val eq
    exact inj _ _ same
  · intro fits
    let ⟨f,inj⟩ := fits
    exact ⟨fun a => (f a).val, fun _ _ eq => inj _ _ (subEq eq), fun a => (f a).property⟩

theorem Wide.mono {S A : P → Prop} (many : Wide L S) (sub : ∀ x, S x → A x) :
    Wide L A := by
  let ⟨f,inj,hit⟩ := many
  exact ⟨f,inj,fun i => sub _ (hit i)⟩

theorem Wide.inhabited {S : P → Prop} (many : Wide L S) (inf : Fits Nat L) :
    ∃ x, S x := by
  let ⟨f,_,hit⟩ := many
  let ⟨g,_⟩ := inf
  exact ⟨f (g 0),hit _⟩

theorem Wide.split {S A B : P → Prop} (many : Wide L S) (inf : Fits Nat L)
    (parts : ∀ x, S x → A x ∨ B x) : Wide L A ∨ Wide L B := by
  let unpack : Sum (Subtype A) (Subtype B) → P
    | .inl a => a.val
    | .inr b => b.val
  have pick (z : Subtype S) : ∃ c, unpack c = z.val := by
    cases parts _ z.property with
    | inl a => exact ⟨.inl ⟨z.val,a⟩,rfl⟩
    | inr b => exact ⟨.inr ⟨z.val,b⟩,rfl⟩
  let g (z : Subtype S) := Classical.choose (pick z)
  have back (z : Subtype S) : unpack (g z) = z.val := Classical.choose_spec (pick z)
  have incl : Fits (Subtype S) (Sum (Subtype A) (Subtype B)) :=
    ⟨g, fun a b eq => subEq ((back a).symm.trans ((congrArg unpack eq).trans (back b)))⟩
  cases Fits.sumSplit inf ((Wide.iffFits.mp many).trans incl) with
  | inl a => exact Or.inl (Wide.iffFits.mpr a)
  | inr b => exact Or.inr (Wide.iffFits.mpr b)

theorem Wide.someColor {S : P → Prop} (many : Wide L S) (inf : Fits Nat L)
    (f : P → C) (finite : HasListing C) :
    ∃ c : C, Wide L (fun x => S x ∧ f x = c) := by
  let ⟨xs, all⟩ := finite
  have hit (cs : List C) (good : Wide L (fun x => S x ∧ f x ∈ cs)) :
      ∃ c : C, Wide L (fun x => S x ∧ f x = c) := by
    induction cs with
    | nil =>
      let ⟨_, _, no⟩ := good.inhabited inf
      cases no
    | cons a cs ih =>
      have part (x : P) (h : S x ∧ f x ∈ a :: cs) :
          (S x ∧ f x = a) ∨ (S x ∧ f x ∈ cs) := by
        cases h.2 with
        | head => exact Or.inl ⟨h.1,rfl⟩
        | tail _ rest => exact Or.inr ⟨h.1,rest⟩
      cases good.split inf part with
      | inl found => exact ⟨a, found⟩
      | inr more => exact ih more
  exact hit xs (many.mono (fun x h => ⟨h,all _⟩))

end Fishbone

-- inner/Fishbone/Thick.lean
/- Large chain extraction without ultrafilters and small inner boundaries. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P : Type u} {L : Type v} {O : Poset P} {A : P → Prop}

structure Thick (L : Type v) (O : Poset P) (U : P → Prop) : Prop where
  seed : ∃ u, U u
  chain : IsChain O U
  tail : ∀ u, U u → Wide L (fun v => U v ∧ O.le u v)

def ThickCofinal (L : Type v) (O : Poset P) : Prop :=
  ∀ U : P → Prop, Thick L O U → ∀ x, ∃ u, U u ∧ O.le x u

theorem WidthLE.wideChain {w : Nat} (width : WidthLE O w) (inf : Fits Nat L)
    (large : Wide L A) :
    ∃ C : P → Prop, IsChain O C ∧ Wide L C ∧ ∀ x, C x → A x := by
  let ⟨f, paint⟩ := width.colors
  let ⟨i, many⟩ := large.someColor inf f (finListing w)
  exact ⟨fun x => A x ∧ f x = i, fun x y hx hy => paint _ _ (hx.2.trans hy.2.symm),
    many, fun _ h => h.1⟩

/-- If the points whose upper tails are small form a large set, they
    themselves are falling thick. Otherwise all large tails stay large when
    those points are deleted. This argument uses only binary partitions. -/
theorem thickPart (inf : Fits Nat L) (chain : IsChain O A) (large : Wide L A) :
    ∃ U : P → Prop, (∀ x, U x → A x) ∧ (Thick L O U ∨ Thick L O.dual U) := by
  let tail (x : P) := Wide L (fun y => A y ∧ O.le x y)
  let low (x : P) := A x ∧ ¬ tail x
  let high (x : P) := A x ∧ tail x
  by_cases many : Wide L low
  · refine ⟨low, fun _ h => h.1, Or.inr ⟨many.inhabited inf,
      fun x y hx hy => chain y x hy.1 hx.1, ?_⟩⟩
    intro x hx
    have split (y : P) (hy : low y) :
        (A y ∧ O.le x y) ∨ (low y ∧ O.le y x) := by
      cases chain x y hx.1 hy.1 with
      | inl le => exact Or.inl ⟨hy.1, le⟩
      | inr ge => exact Or.inr ⟨hy, ge⟩
    cases many.split inf split with
    | inl bad => exact False.elim (hx.2 bad)
    | inr good => exact good
  · have classify (y : P) (hy : A y) : low y ∨ high y := by
      by_cases yes : tail y
      · exact Or.inr ⟨hy,yes⟩
      · exact Or.inl ⟨hy,yes⟩
    have top : Wide L high := Or.elim (large.split inf classify)
      (fun bad => False.elim (many bad)) (fun h => h)
    refine ⟨high, fun _ h => h.1, Or.inl ⟨top.inhabited inf,
      fun x y hx hy => chain x y hx.1 hy.1, ?_⟩⟩
    intro x hx
    have split (y : P) (hy : A y ∧ O.le x y) : low y ∨ (high y ∧ O.le x y) := by
      cases classify y hy.1 with
      | inl bad => exact Or.inl bad
      | inr good => exact Or.inr ⟨good, hy.2⟩
    cases Wide.split hx.2 inf split with
    | inl bad => exact False.elim (many bad)
    | inr good => exact good

theorem WidthLE.wideThick {w : Nat} (width : WidthLE O w) (inf : Fits Nat L)
    (large : Wide L A) :
    ∃ U : P → Prop, (∀ x, U x → A x) ∧ (Thick L O U ∨ Thick L O.dual U) := by
  let ⟨C, chain, enough, inside⟩ := width.wideChain inf large
  let ⟨U, keep, direction⟩ := thickPart inf chain enough
  exact ⟨U, fun x h => inside x (keep x h), direction⟩

theorem Thick.noMaximum (inf : Fits Nat L) (th : Thick L O A) (x : P)
    (bound : ∀ y, A y → O.le y x) : ¬ A x := by
  intro hit
  let ⟨f, sep, stays⟩ := th.tail x hit
  let ⟨g, one⟩ := inf
  have fixed (n : Nat) : f (g n) = x :=
    O.antisymm (bound _ (stays _).1) (stays _).2
  exact Nat.noConfusion (one 0 1 (sep _ _ ((fixed 0).trans (fixed 1).symm)))

structure SmallInner (L : Type v) (O : Poset P) : Prop where
  neighbors : ∀ x, ¬ Wide L (fun y => Incomp O x y)
  intervals : ∀ x y, ¬ Wide L (fun z => O.le x z ∧ O.le z y)

/-- The reduction's exact smallness conclusion after the two cofinality
    properties are established. Applies at every infinite scale. -/
theorem innerSmall {w : Nat} (inf : Fits Nat L) (width : WidthLE O w)
    (rise : ThickCofinal L O) (fall : ThickCofinal L O.dual) : SmallInner L O := by
  constructor
  · intro x many
    let ⟨U, inc, either⟩ := width.wideThick inf many
    cases either with
    | inl up =>
      let ⟨y, member, le⟩ := rise U up x
      exact (inc y member).1 le
    | inr down =>
      let ⟨y, member, le⟩ := fall U down x
      exact (inc y member).2 le
  · intro a b many
    let ⟨U, inside, either⟩ := width.wideThick inf many
    cases either with
    | inl up =>
      let ⟨y, member, le⟩ := rise U up b
      have eq : y = b := O.antisymm (inside y member).2 le
      exact up.noMaximum inf b (fun z h => (inside z h).2) (eq ▸ member)
    | inr down =>
      let ⟨y, member, le⟩ := fall U down a
      have eq : y = a := O.antisymm le (inside y member).1
      exact down.noMaximum inf a (fun z h => (inside z h).1) (eq ▸ member)

/-- At the countable scale only the neighborhood half of SmallInner is
    needed for compactness. No countability of the carrier itself is needed. -/
theorem SmallInner.local (small : SmallInner Nat O) : FiniteNeighborhoods O := by
  intro x
  have no : ¬ Fits Nat (Subtype (Incomp O x)) :=
    fun hit => small.neighbors x (Wide.iffFits.mpr hit)
  let ⟨xs, all⟩ := Fits.listedOfNoNat no
  exact ⟨xs.map Subtype.val, fun y h => FiniteDomain.memMap Subtype.val (all ⟨y,h⟩)⟩

theorem countableInnerRepresentatives {w : Nat} (width : WidthLE O w)
    (rise : ThickCofinal Nat O) (fall : ThickCofinal Nat O.dual) :
    ∃ s : P → P, Represents O s :=
  localRepresentatives O
    (innerSmall ⟨fun n => n, fun _ _ eq => eq⟩ width rise fall).local

end Fishbone

-- supply/Fishbone/WholeRows.lean
/- Whole-row supply on a single fiber carrying a thick tail. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {P : Type u} {L : Type v} {C : Type w} {O : Poset P}
  {A U : P → Prop} {r : P → P}

/-- Bound all but a small subset of a single bad color by one point
    of the thick tail. Otherwise that bad color would itself be thick
    and therefore cofinal, which the designated forbidden cone rules out. -/
theorem boundBadChain (inf : Fits Nat L) (cof : ThickCofinal L O)
    (th : Thick L O U) (bad : IsChain O A)
    (miss : ∃ a, ∀ b, A b → ¬ O.le a b) :
    ∃ u, U u ∧ ¬ Wide L (fun b => A b ∧ ¬ O.le b u) := by
  apply Classical.byContradiction
  intro none
  have many (u : P) (hu : U u) : Wide L (fun b => A b ∧ ¬ O.le b u) :=
    Classical.byContradiction (fun h => none ⟨u, hu, h⟩)
  let ⟨u,hu⟩ := th.seed
  let ⟨b,hb,_⟩ := (many u hu).inhabited inf
  have large : Thick L O A := by
    refine ⟨⟨b,hb⟩,bad,?_⟩
    intro y hy
    let ⟨t,ht,yt⟩ := cof U th y
    apply (many t ht).mono
    intro z hz
    cases bad y z hy hz.1 with
    | inl yz => exact ⟨hz.1,yz⟩
    | inr zy => exact False.elim (hz.2 (O.trans zy yt))
  let ⟨a, avoid⟩ := miss
  let ⟨y, hy, ay⟩ := cof A large a
  exact avoid y hy ay

/-- Collect finitely many bounds by repeatedly taking a larger element
    in the given chain. Start from any specified point on that chain. -/
theorem finiteBounds (chain : IsChain O U) (start : P) (seed : U start)
    (ok : C → P → Prop) (existsBound : ∀ c, ∃ x, U x ∧ ok c x)
    (preserved : ∀ c x y, ok c x → O.le x y → ok c y)
    (finite : HasListing C) :
    ∃ u, U u ∧ O.le start u ∧ ∀ c, ok c u := by
  have collect (xs : List C) : ∃ u, U u ∧ O.le start u ∧ ∀ c, c ∈ xs → ok c u := by
    induction xs with
    | nil => exact ⟨start, seed, O.refl _, fun _ h => by cases h⟩
    | cons b xs ih =>
      let ⟨u,hu,su,all⟩ := ih
      let ⟨v,hv,bv⟩ := existsBound b
      cases chain u v hu hv with
      | inl uv =>
        refine ⟨v,hv,O.trans su uv,?_⟩
        intro c hc
        cases hc with
        | head => exact bv
        | tail _ h => exact preserved _ _ _ (all c h) uv
      | inr vu =>
        refine ⟨u,hu,su,?_⟩
        intro c hc
        cases hc with
        | head => exact preserved _ _ _ bv vu
        | tail _ h => exact all c h
  let ⟨xs,cover⟩ := finite
  let ⟨u,hu,le,all⟩ := collect xs
  exact ⟨u,hu,le,fun c => all c (cover c)⟩

/-- Outside a principal upward cone only a small number of points fail
    to lie below one sufficiently late point of the supplied tail. -/
theorem boundBadPoints {n : Nat} (width : WidthLE O n) (inf : Fits Nat L)
    (cof : ThickCofinal L O) (th : Thick L O U) (a : P) :
    ∃ u, U u ∧ O.le a u ∧ ¬ Wide L (fun b => (¬ O.le a b) ∧ ¬ O.le b u) := by
  let ⟨f,paint⟩ := width.colors
  let bad (i : Fin n) (b : P) := (¬ O.le a b) ∧ f b = i
  let ok (i : Fin n) (u : P) := ¬ Wide L (fun b => bad i b ∧ ¬ O.le b u)
  have each (i : Fin n) : ∃ u, U u ∧ ok i u := by
    apply boundBadChain inf cof th
    · exact fun x y hx hy => paint x y (hx.2.trans hy.2.symm)
    · exact ⟨a, fun _ h => h.1⟩
  have later (i : Fin n) (x y : P) (prev : ok i x) (xy : O.le x y) : ok i y :=
    fun many => prev (Wide.mono many (fun _ h => ⟨h.1, fun bx => h.2 (O.trans bx xy)⟩))
  let ⟨start,seed,above⟩ := cof U th a
  let ⟨u,hu,su,common⟩ := finiteBounds th.chain start seed ok each later (finListing n)
  refine ⟨u,hu,O.trans above su,?_⟩
  intro many
  let ⟨i,much⟩ := many.someColor inf f (finListing n)
  exact common i (much.mono (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩))

theorem Represents.injectiveOnChain (rep : Represents O r) (chain : IsChain O U)
    {x y : P} (hx : U x) (hy : U y) (same : r x = r y) : x = y := by
  cases chain x y hx hy with
  | inl xy => exact rep.anti x y same xy
  | inr yx => exact (rep.anti y x same.symm yx).symm

/-- Distinct target rows are counted via any one chain of witnesses. -/
theorem Represents.rowsFromChain (rep : Represents O r) (chain : IsChain O U)
    (good : P → Prop)
    (many : Wide L (fun x => U x ∧ ∀ b, r b = r x → good b)) :
    Wide L (Whole r good) := by
  let ⟨f,inj,ok⟩ := many
  let g (i : L) : Subtype (Fixed r) := ⟨r (f i),rep.idem _⟩
  refine ⟨g, ?_, fun i => (ok i).2⟩
  intro i j eq
  have same := congrArg Subtype.val eq
  exact inj _ _ (rep.injectiveOnChain chain (ok i).1 (ok j).1 same)

/-- Whole rows of any supplied representation inside an arbitrary
    principal upward cone: no selection of specially favorable rows. -/
theorem wholeRowsAbove {n : Nat} (width : WidthLE O n) (inf : Fits Nat L)
    (cof : ThickCofinal L O) (th : Thick L O U)
    (rep : Represents O r) (a : P) : Wide L (Whole r (O.le a)) := by
  let ⟨u,hu,au,small⟩ := boundBadPoints width inf cof th a
  let okay (x : P) := U x ∧ ∀ b, r b = r x → O.le a b
  let spoilt (x : P) := U x ∧ ∃ b, r b = r x ∧ (¬ O.le a b) ∧ ¬ O.le b u
  have split (x : P) (hx : U x ∧ O.le u x) : okay x ∨ spoilt x := by
    by_cases all : ∀ b, r b = r x → O.le a b
    · exact Or.inl ⟨hx.1,all⟩
    refine Or.inr ⟨hx.1,?_⟩
    apply Classical.byContradiction
    intro no
    apply all
    intro b same
    apply Classical.byContradiction
    intro bad
    refine no ⟨b, same, bad, ?_⟩
    intro bu
    have eq := rep.anti b x same (O.trans bu hx.2)
    exact bad (eq.symm ▸ O.trans au hx.2)
  cases (th.tail u hu).split inf split with
  | inl good => exact rep.rowsFromChain th.chain _ good
  | inr bad =>
    let ⟨f,inj,hit⟩ := bad
    let g (i : L) := Classical.choose (hit i).2
    have chosen (i : L) : r (g i) = r (f i) ∧ (¬ O.le a (g i)) ∧ ¬ O.le (g i) u :=
      Classical.choose_spec (hit i).2
    apply False.elim
    apply small
    refine ⟨g, ?_, fun i => (chosen i).2⟩
    intro i j eq
    have same := (chosen i).1.symm.trans ((congrArg r eq).trans (chosen j).1)
    exact inj _ _ (rep.injectiveOnChain th.chain (hit i).1 (hit j).1 same)


/-- A wide family of suborder rows remains a family of whole ambient rows
    when the suborder is a union of rows. Closure under the retraction
    alone would not justify whole-row transport in this direction. -/
theorem liftWhole {K : P → Prop} {t : Subtype K → Subtype K}
    (agrees : ∀ x, (t x).val = r x.val)
    (stays : ∀ x y, K x → r x = r y → K y)
    (good : P → Prop) (rows : Wide L (Whole t (fun b => good b.val))) :
    Wide L (Whole r good) := by
  let ⟨f, inj, eligible⟩ := rows
  have fix (i : L) : r (f i).val.val = (f i).val.val :=
    (agrees (f i).val).symm.trans (congrArg Subtype.val (f i).property)
  let g (i : L) : Subtype (Fixed r) := ⟨(f i).val.val, fix i⟩
  refine ⟨g, ?_, ?_⟩
  · intro i j eq
    have same := congrArg Subtype.val eq
    exact inj _ _ (subEq (subEq same))
  · intro i b hb
    have inside : K b := stays _ _ (f i).val.property ((fix i).trans hb.symm)
    exact eligible i ⟨b,inside⟩ (subEq ((agrees ⟨b,inside⟩).trans hb))

/-- The one-fiber supply argument, with the desired cone allowed to
    start outside the fiber. Only one point of entry is needed. -/
theorem wholeRowsMeetingCone {n : Nat} (width : WidthLE O n) (inf : Fits Nat L)
    (rep : Represents O r) (K : P → Prop)
    (stays : ∀ x y, K x → r x = r y → K y)
    (cof : ThickCofinal L (O.induced K))
    (tail : ∃ V, Thick L (O.induced K) V)
    (good : P → Prop) (a : Subtype K)
    (cone : ∀ b : Subtype K, O.le a.val b.val → good b.val) :
    Wide L (Whole r good) := by
  let ⟨t, rt, agrees⟩ := rep.restrict K (fun x hx => stays x _ hx (rep.idem x).symm)
  let ⟨V, thick⟩ := tail
  have rows := wholeRowsAbove (width.induced K) inf cof thick rt a
  apply liftWhole agrees stays good
  exact rows.mono (fun _ h b hb => cone b (h b hb))

end Fishbone

-- cuts/Fishbone/Rising.lean
/- Generated ends, their strong order, and unions of chains of ends.
   A finite coloring replaces the cofinal recursion at a union cut. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {P : Type u} {L : Type v} {C : Type w} {O : Poset P}
  {D E F U : P → Prop} {S : (P → Prop) → Prop}

def Spans (O : Poset P) (D U : P → Prop) : Prop :=
  ∀ x, D x ↔ ∃ y, U y ∧ O.le x y

def Rising (L : Type v) (O : Poset P) (D : P → Prop) : Prop :=
  ∃ U : P → Prop, Thick L O U ∧ Spans O D U

def Upper (O : Poset P) (D : P → Prop) (x : P) : Prop :=
  ∀ y, D y → O.le y x

def Before (O : Poset P) (D E : P → Prop) : Prop :=
  ∃ x, E x ∧ Upper O D x

def subsets (P : Type u) : Poset (P → Prop) where
  le := fun A B => ∀ x, A x → B x
  refl := fun _ _ h => h
  trans := fun f g _ hx => g _ (f _ hx)
  antisymm := fun f g => funext (fun x => propext ⟨f x,g x⟩)

theorem Spans.member (sp : Spans O D U) {x : P} (hx : U x) : D x :=
  (sp _).mpr ⟨x,hx,O.refl x⟩

theorem Rising.down (endD : Rising L O D) {x y : P} (le : O.le x y) (hy : D y) : D x := by
  let ⟨_,_,sp⟩ := endD
  let ⟨u,hu,yu⟩ := (sp y).mp hy
  exact (sp x).mpr ⟨u,hu,O.trans le yu⟩

theorem Rising.nonempty (endD : Rising L O D) : ∃ x, D x := by
  let ⟨_,th,sp⟩ := endD
  let ⟨x,hx⟩ := th.seed
  exact ⟨x,sp.member hx⟩

theorem Rising.avoids (endD : Rising L O D) (inf : Fits Nat L)
    {x : P} (inside : D x) (top : Upper O D x) : False := by
  let ⟨U,th,sp⟩ := endD
  let ⟨u,hu,xu⟩ := (sp x).mp inside
  exact th.noMaximum inf u (fun y hy => O.trans (top y (sp.member hy)) xu) hu

theorem Upper.up {x y : P} (h : Upper O D x) (xy : O.le x y) : Upper O D y :=
  fun _ hz => O.trans (h _ hz) xy

theorem Before.incl (h : Before O D E) (endE : Rising L O E) : (subsets P).le D E := by
  let ⟨x,hx,above⟩ := h
  exact fun y hy => endE.down (above y hy) hx

theorem Before.lt (h : Before O D E) (endD : Rising L O D) (inf : Fits Nat L) :
    ¬ (subsets P).le E D := by
  let ⟨x,hx,above⟩ := h
  exact fun sub => endD.avoids inf (sub x hx) above

theorem Before.trans (h : Before O D E) (k : Before O E F)
    (endE : Rising L O E) : Before O D F := by
  let ⟨x,hx,above⟩ := k
  exact ⟨x,hx,fun y hy => above y (h.incl endE y hy)⟩

theorem Rising.pair (endD : Rising L O D) {a b : P} (ha : D a) (hb : D b) :
    ∃ u, D u ∧ O.le a u ∧ O.le b u := by
  let ⟨U,th,sp⟩ := endD
  let ⟨x,hx,ax⟩ := (sp _).mp ha
  let ⟨y,hy,by'⟩ := (sp _).mp hb
  cases th.chain _ _ hx hy with
  | inl xy => exact ⟨y, sp.member hy, O.trans ax xy, by'⟩
  | inr yx => exact ⟨x, sp.member hx, ax, O.trans by' yx⟩

/-- One color is large on every tail simultaneously. -/
theorem Thick.monoColor (th : Thick L O U) (inf : Fits Nat L)
    (f : P → C) (fin : HasListing C) :
    ∃ c, ∀ u, U u → Wide L (fun y => (U y ∧ O.le u y) ∧ f y = c) := by
  let bad (c : C) (u : P) := ¬ Wide L (fun y => (U y ∧ O.le u y) ∧ f y = c)
  apply Classical.byContradiction
  intro none
  have each (c : C) : ∃ u, U u ∧ bad c u := by
    apply Classical.byContradiction
    intro no
    exact none ⟨c, fun u hu => Classical.byContradiction (fun h => no ⟨u,hu,h⟩)⟩
  have later (c : C) (x y : P) (b : bad c x) (xy : O.le x y) : bad c y :=
    fun many => b (Wide.mono many (fun _ h => ⟨⟨h.1.1,O.trans xy h.1.2⟩,h.2⟩))
  let ⟨u,hu⟩ := th.seed
  let ⟨v,hv,_,all⟩ := finiteBounds th.chain u hu bad each later fin
  let ⟨c,yes⟩ := (th.tail v hv).someColor inf f fin
  exact all c yes

def GeneratedIn (L : Type v) (O : Poset P) (f : P → C) (D : P → Prop) (c : C) : Prop :=
  ∃ U : P → Prop, Thick L O U ∧ Spans O D U ∧ ∀ u, U u → f u = c

theorem Rising.color (endD : Rising L O D) (inf : Fits Nat L)
    (f : P → C) (fin : HasListing C) : ∃ c, GeneratedIn L O f D c := by
  let ⟨U,th,sp⟩ := endD
  let ⟨c,all⟩ := th.monoColor inf f fin
  let A (x : P) := U x ∧ f x = c
  have later (x : P) (hx : U x) : ∃ y, A y ∧ O.le x y := by
    let ⟨y,⟨hy,xy⟩,fy⟩ := (all x hx).inhabited inf
    exact ⟨y,⟨hy,fy⟩,xy⟩
  let ⟨u,hu⟩ := th.seed
  let ⟨a,ha,_⟩ := later u hu
  refine ⟨c,A,⟨⟨a,ha⟩, fun x y hx hy => th.chain _ _ hx.1 hy.1, ?_⟩, ?_,
    fun x hx => hx.2⟩
  · exact fun x hx => (all x hx.1).mono (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
  · intro x
    constructor
    · intro dx
      let ⟨v,hv,xv⟩ := (sp x).mp dx
      let ⟨y,hy,vy⟩ := later v hv
      exact ⟨y,hy,O.trans xv vy⟩
    · intro yes
      let ⟨y,hy,xy⟩ := yes
      exact (sp x).mpr ⟨y,hy.1,xy⟩

/-- In a nonempty chain, the union of finitely many noncofinal sets
    cannot cover. Here sets are allowed to overlap. -/
theorem cofinalClass (chain : IsChain O U) (seed : ∃ x, U x)
    (fin : HasListing C) (tag : P → C → Prop)
    (cover : ∀ x, U x → ∃ c, tag x c) :
    ∃ c, ∀ x, U x → ∃ y, U y ∧ O.le x y ∧ tag y c := by
  let bad (c : C) (x : P) := ¬ ∃ y, U y ∧ O.le x y ∧ tag y c
  apply Classical.byContradiction
  intro none
  have each (c : C) : ∃ x, U x ∧ bad c x := by
    apply Classical.byContradiction
    intro no
    exact none ⟨c, fun x hx => Classical.byContradiction (fun h => no ⟨x,hx,h⟩)⟩
  have later (c : C) (x y : P) (h : bad c x) (le : O.le x y) : bad c y := by
    intro yes
    let ⟨z,hz,yz,cg⟩ := yes
    exact h ⟨z,hz,O.trans le yz,cg⟩
  let ⟨u,hu⟩ := seed
  let ⟨v,hv,_,all⟩ := finiteBounds chain u hu bad each later fin
  let ⟨c,hc⟩ := cover v hv
  exact all c ⟨v,hv,O.refl v,hc⟩

def EndUnion (S : (P → Prop) → Prop) (x : P) : Prop :=
  ∃ D, S D ∧ D x

/-- A nonempty inclusion-chain of rising ends has a rising union,
    with no cofinality or regularity assumption and no choice of a
    transfinite sequence of cuts. One cofinal generator color suffices. -/
theorem risingUnion {n : Nat} (width : WidthLE O n) (inf : Fits Nat L)
    (chain : IsChain (subsets P) S) (seed : ∃ D, S D)
    (real : ∀ D, S D → Rising L O D) : Rising L O (EndUnion S) := by
  let ⟨f,paint⟩ := width.colors
  let ⟨c,all⟩ := cofinalClass chain seed (finListing n) (GeneratedIn L O f)
    (fun D h => (real D h).color inf f (finListing n))
  let A (x : P) := ∃ D, S D ∧ ∃ U, Thick L O U ∧ Spans O D U ∧
    (∀ y, U y → f y = c) ∧ U x
  have forward (x : P) (hx : EndUnion S x) : ∃ y, A y ∧ O.le x y := by
    let ⟨D,hD,dx⟩ := hx
    let ⟨E,hE,sub,U,th,sp,fg⟩ := all D hD
    let ⟨y,hy,xy⟩ := (sp x).mp (sub x dx)
    exact ⟨y, ⟨E,hE,U,th,sp,fg,hy⟩,xy⟩
  let ⟨D,hD⟩ := seed
  let ⟨x,hx⟩ := (real D hD).nonempty
  let ⟨a,ha,_⟩ := forward x ⟨D,hD,hx⟩
  have tag (x : P) (ax : A x) : f x = c := by
    let ⟨_,_,_,_,_,fg,hx⟩ := ax
    exact fg x hx
  refine ⟨A,⟨⟨a,ha⟩, fun x y ax ay => paint _ _ ((tag x ax).trans (tag y ay).symm),
    ?_⟩, ?_⟩
  · intro y ay
    let ⟨E,hE,U,th,sp,fg,hy⟩ := ay
    exact (th.tail _ hy).mono (fun z hz => ⟨⟨E,hE,U,th,sp,fg,hz.1⟩,hz.2⟩)
  · intro y
    refine ⟨forward y, ?_⟩
    intro hit
    let ⟨z,⟨E,hE,U,_,sp,_,hz⟩,yz⟩ := hit
    exact ⟨E,hE,(sp y).mpr ⟨z,hz,yz⟩⟩

variable {n : Nat} {f : P → Fin n} {c : Fin n}

/-- A point of the generator color, if outside its lower closure, is
    above the entire closure. -/
theorem GeneratedIn.upper (gen : GeneratedIn L O f D c) (paint : Colors O f)
    {x : P} (same : f x = c) (outside : ¬ D x) : Upper O D x := by
  let ⟨U,_,sp,tag⟩ := gen
  intro y dy
  let ⟨u,hu,yu⟩ := (sp _).mp dy
  cases paint x u (same.trans (tag _ hu).symm) with
  | inl xu => exact False.elim (outside ((sp _).mpr ⟨u,hu,xu⟩))
  | inr ux => exact O.trans yu ux

theorem GeneratedIn.before (gen : GeneratedIn L O f D c) (paint : Colors O f)
    (next : GeneratedIn L O f E c) (notSub : ¬ (subsets P).le E D) :
    Before O D E := by
  apply Classical.byContradiction
  intro none
  let ⟨U,_,sp,tag⟩ := next
  have real : Rising L O D := by
    let ⟨V,t,s,_⟩ := gen
    exact ⟨V,t,s⟩
  apply notSub
  intro x hx
  let ⟨u,hu,xu⟩ := (sp x).mp hx
  exact real.down xu (Classical.byContradiction (fun missing =>
    none ⟨u,sp.member hu,gen.upper paint (tag u hu) missing⟩))

theorem GeneratedIn.ordered (gen : GeneratedIn L O f D c) (paint : Colors O f)
    (next : GeneratedIn L O f E c) :
    D = E ∨ Before O D E ∨ Before O E D := by
  by_cases first : (subsets P).le E D
  · by_cases second : (subsets P).le D E
    · exact Or.inl ((subsets P).antisymm second first)
    exact Or.inr (Or.inr (next.before paint gen second))
  exact Or.inr (Or.inl (gen.before paint next first))

end Fishbone

-- cuts/Fishbone/Selected.lean
/- Strong end order; reduction to left-greedy selection; union cuts. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P : Type u} {L : Type v} {O : Poset P} {n : Nat}
  {D E F : P → Prop} {S : (P → Prop) → Prop}

/-- A linear extension is represented by its weak relation. The omitted
    point has a witness in the selected chain to its left. -/
def GreedyAt (n : Nat) : Prop :=
  ∀ (Q : Type u) (R T : Poset Q), WidthLE R n →
    (∀ x y, R.le x y → T.le x y) → (∀ x y, T.le x y ∨ T.le y x) →
    ∃ A : Q → Prop, IsChain R A ∧
      ∀ y, (¬ A y) → ∃ x, A x ∧ T.le x y ∧ Incomp R x y

def endOrder (O : Poset P) (inf : Fits Nat L) : Poset (Subtype (Rising L O)) where
  le := fun a b => a = b ∨ Before O a.val b.val
  refl := fun _ => Or.inl rfl
  trans := by
    intro a b c ab bc
    cases ab with
    | inl eq => exact eq.symm ▸ bc
    | inr h =>
      cases bc with
      | inl eq => exact Or.inr (eq ▸ h)
      | inr k => exact Or.inr (h.trans k b.property)
  antisymm := by
    intro a b ab ba
    cases ab with
    | inl eq => exact eq
    | inr h =>
      cases ba with
      | inl eq => exact eq.symm
      | inr k => exact False.elim (h.lt a.property inf (k.incl a.property))

theorem WidthLE.ends (w : WidthLE O n) (inf : Fits Nat L) : WidthLE (endOrder O inf) n := by
  let ⟨f,paint⟩ := w.colors
  let I := Subtype (Rising L O)
  let color (a : I) := Classical.choose (a.property.color inf f (finListing n))
  have given (a : I) : GeneratedIn L O f a.val (color a) :=
    Classical.choose_spec (a.property.color inf f (finListing n))
  apply Colors.width (f := color)
  intro a b same
  have also : GeneratedIn L O f b.val (color a) := same.symm ▸ given b
  cases (given a).ordered paint also with
  | inl eq => exact Or.inl (Or.inl (subEq eq))
  | inr lt =>
    cases lt with
    | inl ab => exact Or.inl (Or.inr ab)
    | inr ba => exact Or.inr (Or.inr ba)

/-- S is a chain of ends in the strong order. Each excluded rising end
    fails to bound some selected predecessor which does not contain it. -/
structure Selected (L : Type v) (O : Poset P) (S : (P → Prop) → Prop) : Prop where
  real : ∀ D, S D → Rising L O D
  line : ∀ D E, S D → S E → D = E ∨ Before O D E ∨ Before O E D
  missing : ∀ D, Rising L O D → ¬ S D →
    ∃ E, S E ∧ (¬ Before O E D) ∧ ¬ (subsets P).le D E

theorem selectEnds (w : WidthLE O n) (inf : Fits Nat L) (greedy : GreedyAt.{u} n) :
    ∃ S, Selected L O S := by
  let I := Subtype (Rising L O)
  let A := (subsets P).induced (Rising L O)
  let ⟨T,ext,total⟩ := linearExtension A
  have respects (a b : I) (h : (endOrder O inf).le a b) : T.le a b := by
    apply ext
    cases h with
    | inl eq => exact eq ▸ A.refl _
    | inr lt => exact lt.incl b.property
  let ⟨K,chain,loss⟩ := greedy I (endOrder O inf) T (w.ends inf) respects total
  let S (D : P → Prop) := ∃ d : I, d.val = D ∧ K d
  refine ⟨S,?_,?_,?_⟩
  · intro D h
    let ⟨a,eq,_⟩ := h
    exact eq ▸ a.property
  · intro D E sD sE
    let ⟨a,da,ha⟩ := sD
    let ⟨b,eb,hb⟩ := sE
    subst D
    subst E
    cases chain a b ha hb with
    | inl ab =>
      cases ab with
      | inl eq => exact Or.inl (congrArg Subtype.val eq)
      | inr lt => exact Or.inr (Or.inl lt)
    | inr ba =>
      cases ba with
      | inl eq => exact Or.inl (congrArg Subtype.val eq.symm)
      | inr lt => exact Or.inr (Or.inr lt)
  · intro D real absent
    let d : I := ⟨D,real⟩
    let ⟨a,ha,earlier,apart⟩ := loss d (fun hit => absent ⟨d,rfl,hit⟩)
    refine ⟨a.val, ⟨a,rfl,ha⟩, fun lt => apart.1 (Or.inr lt), ?_⟩
    intro sub
    have eq := T.antisymm earlier (ext d a sub)
    exact apart.1 (Or.inl eq)

def Earlier (O : Poset P) (S : (P → Prop) → Prop) (D E : P → Prop) : Prop :=
  S E ∧ Before O E D

def HasBound (O : Poset P) (S : (P → Prop) → Prop) (D : P → Prop) : Prop :=
  ∃ v, D v ∧ ∀ E, Earlier O S D E → Upper O E v

theorem Selected.inclusion (sel : Selected L O S) : IsChain (subsets P) S := by
  intro D E d e
  cases sel.line _ _ d e with
  | inl eq => exact Or.inl (eq ▸ (subsets P).refl _)
  | inr lt =>
    cases lt with
    | inl de => exact Or.inl (de.incl (sel.real _ e))
    | inr ed => exact Or.inr (ed.incl (sel.real _ d))

theorem Selected.lower (sel : Selected L O S)
    (d : S D) (e : S E) (notAfter : ¬ Before O D E) : (subsets P).le E D := by
  cases sel.line _ _ d e with
  | inl eq => exact eq ▸ (subsets P).refl _
  | inr lt =>
    cases lt with
    | inl de => exact False.elim (notAfter de)
    | inr ed => exact ed.incl (sel.real _ d)

theorem Selected.interpolate (sel : Selected L O S)
    (no : ¬ HasBound O S D) (e : S E) (ed : Before O E D) :
    ∃ F, S F ∧ Before O E F ∧ Before O F D := by
  apply Classical.byContradiction
  intro none
  let ⟨v,hv,above⟩ := ed
  apply no
  refine ⟨v,hv,?_⟩
  intro F hF y hy
  exact above y (sel.lower e hF.1 (fun ef => none ⟨F,hF.1,ef,hF.2⟩) y hy)

/-- The no-bound case of the whole-row lemma: the selected end is
    exactly the union of its selected strict predecessors. -/
theorem Selected.unionEq (sel : Selected L O S) (w : WidthLE O n) (inf : Fits Nat L)
    (d : S D) (no : ¬ HasBound O S D) : D = EndUnion (Earlier O S D) := by
  let A := Earlier O S D
  let B := EndUnion A
  have chain : IsChain (subsets P) A := fun _ _ e f => sel.inclusion _ _ e.1 f.1
  have seed : ∃ E, A E := by
    apply Classical.byContradiction
    intro empty
    let ⟨v,hv⟩ := (sel.real _ d).nonempty
    exact no ⟨v,hv,fun E h => False.elim (empty ⟨E,h⟩)⟩
  have real : Rising L O B := risingUnion w inf chain seed (fun E h => sel.real E h.1)
  have sub : (subsets P).le B D := by
    intro x hx
    let ⟨_,h,hx⟩ := hx
    exact h.2.incl (sel.real _ d) x hx
  have selected : S B := by
    apply Classical.byContradiction
    intro absent
    let ⟨E,e,notBefore,notContains⟩ := sel.missing B real absent
    have ed : Before O E D := Classical.byContradiction (fun notEarlier =>
      notContains ((subsets P).trans sub (sel.lower e d notEarlier)))
    let ⟨F,hf,ef,fd⟩ := sel.interpolate no e ed
    let ⟨x,hx,bound⟩ := ef
    exact notBefore ⟨x,⟨F,⟨hf,fd⟩,hx⟩,bound⟩
  have eq := sel.line _ _ d selected
  cases eq with
  | inl same => exact same
  | inr cmp =>
    cases cmp with
    | inl db => exact False.elim (db.lt (sel.real _ d) inf sub)
    | inr bd =>
      let ⟨v,hv,bound⟩ := bd
      exact False.elim (no ⟨v,hv,fun E h y hy => bound y ⟨E,h,hy⟩⟩)

end Fishbone

-- cuts/Fishbone/Profile.lean
/- Transport through fibers and the exclusion observation. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {P : Type u} {L : Type v} {Q : Type w} {O : Poset P} {R : Poset Q}
  {D U : P → Prop} {S : (P → Prop) → Prop} {j : Q → P}

def Image (j : Q → P) (V : Q → Prop) (x : P) : Prop :=
  ∃ q, V q ∧ j q = x

structure Embeds (R : Poset Q) (O : Poset P) (j : Q → P) : Prop where
  sep : Separates j
  rel : ∀ a b, R.le a b ↔ O.le (j a) (j b)

theorem inducedEmbeds (O : Poset P) (K : P → Prop) :
    Embeds (O.induced K) O (@Subtype.val P K) :=
  ⟨fun _ _ h => subEq h, fun _ _ => Iff.rfl⟩

theorem Wide.pull (many : Wide L U) (j : Q → P) (cover : ∀ x, U x → ∃ q, j q = x) :
    Wide L (fun q => U (j q)) := by
  let ⟨f,inj,hit⟩ := many
  let g (i : L) := Classical.choose (cover _ (hit i))
  have eq (i : L) : j (g i) = f i := Classical.choose_spec (cover _ (hit i))
  refine ⟨g,?_,fun i => Eq.mp (congrArg U (eq i).symm) (hit i)⟩
  intro a b same
  exact inj _ _ ((eq a).symm.trans ((congrArg j same).trans (eq b)))

theorem Thick.image {V : Q → Prop} (th : Thick L R V) (map : Embeds R O j) :
    Thick L O (Image j V) := by
  let ⟨v,hv⟩ := th.seed
  refine ⟨⟨j v,v,hv,rfl⟩,?_,?_⟩
  · intro x y hx hy
    let ⟨a,ha,ax⟩ := hx
    let ⟨b,hb,by'⟩ := hy
    subst x
    subst y
    cases th.chain _ _ ha hb with
    | inl ab => exact Or.inl ((map.rel _ _).mp ab)
    | inr ba => exact Or.inr ((map.rel _ _).mp ba)
  · intro x hx
    let ⟨a,ha,ax⟩ := hx
    subst x
    let ⟨f,inj,hit⟩ := th.tail _ ha
    exact ⟨fun i => j (f i),fun i k eq => inj _ _ (map.sep _ _ eq),
      fun i => ⟨⟨f i,(hit i).1,rfl⟩,(map.rel _ _).mp (hit i).2⟩⟩

theorem Thick.pull (th : Thick L O U) (map : Embeds R O j)
    (cover : ∀ x, U x → ∃ q, j q = x) :
    Thick L R (fun q => U (j q)) := by
  let ⟨u,hu⟩ := th.seed
  let ⟨a,eq⟩ := cover _ hu
  refine ⟨⟨a,eq.symm ▸ hu⟩,?_,?_⟩
  · intro x y hx hy
    cases th.chain _ _ hx hy with
    | inl xy => exact Or.inl ((map.rel _ _).mpr xy)
    | inr yx => exact Or.inr ((map.rel _ _).mpr yx)
  · intro x hx
    have many := (th.tail _ hx).pull j (fun y hy => cover y hy.1)
    exact many.mono (fun _ h => ⟨h.1,(map.rel _ _).mpr h.2⟩)

theorem Thick.cut (th : Thick L O U) {x : P} (hx : U x) :
    Thick L O (fun y => U y ∧ O.le x y) := by
  refine ⟨⟨x,hx,O.refl x⟩,fun _ _ a b => th.chain _ _ a.1 b.1, ?_⟩
  intro y hy
  exact (th.tail _ hy.1).mono (fun _ h => ⟨⟨h.1,O.trans hy.2 h.2⟩,h.2⟩)

theorem ThickCofinal.pull (cof : ThickCofinal L O) (map : Embeds R O j) :
    ThickCofinal L R := by
  intro V th x
  let ⟨_,⟨a,ha,eq⟩,above⟩ := cof _ (th.image map) (j x)
  exact ⟨a,ha,(map.rel _ _).mpr (eq.symm ▸ above)⟩

def Core (O : Poset P) (S : (P → Prop) → Prop) (x : P) : Prop :=
  ∀ D, S D → D x ∨ Upper O D x

def profile (O : Poset P) (S : (P → Prop) → Prop) (x : Subtype (Core O S)) :
    Subtype S → Prop := fun d => d.val x.val

theorem Selected.force (sel : Selected L O S)
    (th : Thick L O U) (sp : Spans O D U) (keep : ∀ x, U x → Core O S x) :
    S D := by
  apply Classical.byContradiction
  intro absent
  let ⟨E,e,notBefore,notSub⟩ := sel.missing D ⟨U,th,sp⟩ absent
  apply notSub
  intro x dx
  let ⟨u,hu,xu⟩ := (sp x).mp dx
  cases keep u hu E e with
  | inl eu => exact (sel.real _ e).down xu eu
  | inr above => exact False.elim (notBefore ⟨u,sp.member hu,above⟩)

/-- Every subset of a single profile inherits the cofinality property.
    No spine, representation, or nonempty fiber is assumed. -/
theorem Selected.fiber (sel : Selected L O S) (map : Embeds R O j)
    (keep : ∀ q, Core O S (j q))
    (same : ∀ D, S D → ∀ a b, D (j a) → D (j b)) :
    ThickCofinal L R := by
  intro V th q
  let A := Image j V
  let E (x : P) := ∃ y, A y ∧ O.le x y
  have inside (y : P) (hy : A y) : Core O S y := by
    let ⟨a,_,eq⟩ := hy
    exact eq ▸ keep a
  have e : S E := sel.force (th.image map) (fun _ => Iff.rfl) inside
  let ⟨v,hv⟩ := th.seed
  have ev : E (j v) := ⟨j v,⟨v,hv,rfl⟩,O.refl _⟩
  let ⟨_,⟨a,ha,eq⟩,above⟩ := same E e v q ev
  exact ⟨a,ha,(map.rel _ _).mpr (eq.symm ▸ above)⟩

theorem profileApart {x y : Subtype (Core O S)}
    (different : profile O S x ≠ profile O S y) :
    O.le x.val y.val ∨ O.le y.val x.val := by
  apply Classical.byContradiction
  intro none
  apply different
  apply funext
  intro d
  apply propext
  constructor
  · intro dx
    cases y.property _ d.property with
    | inl dy => exact dy
    | inr above => exact False.elim (none (Or.inl (above _ dx)))
  · intro dy
    cases x.property _ d.property with
    | inl dx => exact dx
    | inr above => exact False.elim (none (Or.inr (above _ dy)))

theorem sameProfile {r : Subtype (Core O S) → Subtype (Core O S)}
    (rep : Represents (O.induced (Core O S)) r) {x y : Subtype (Core O S)}
    (eq : r x = r y) : profile O S x = profile O S y := by
  apply Classical.byContradiction
  intro different
  cases profileApart different with
  | inl xy => exact different (congrArg (profile O S) (rep.anti _ _ eq xy))
  | inr yx => exact different (congrArg (profile O S) (rep.anti _ _ eq.symm yx).symm)

theorem sameMembership {r : Subtype (Core O S) → Subtype (Core O S)}
    (rep : Represents (O.induced (Core O S)) r) {x y : Subtype (Core O S)}
    (eq : r x = r y) (d : S D) (inside : D x.val) : D y.val :=
  Eq.mp (congrFun (sameProfile rep eq) ⟨D,d⟩) inside

def Atom (O : Poset P) (S : (P → Prop) → Prop) (t : Subtype S → Prop)
    (x : Subtype (Core O S)) : Prop := profile O S x = t

def atomOrder (O : Poset P) (S : (P → Prop) → Prop) (t : Subtype S → Prop) :=
  (O.induced (Core O S)).induced (Atom O S t)

def atomValue (O : Poset P) (S : (P → Prop) → Prop) (t : Subtype S → Prop)
    (x : Subtype (Atom O S t)) : P := x.val.val

theorem atomEmbeds (t : Subtype S → Prop) :
    Embeds (atomOrder O S t) O (atomValue O S t) :=
  ⟨fun _ _ h => subEq (subEq h), fun _ _ => Iff.rfl⟩

theorem Selected.atomCofinal (sel : Selected L O S) (t : Subtype S → Prop) :
    ThickCofinal L (atomOrder O S t) := by
  apply sel.fiber (atomEmbeds t) (fun q => q.val.property)
  intro D d a b h
  exact Eq.mp (congrFun (a.property.trans b.property.symm) ⟨D,d⟩) h

theorem glueAtoms
    (pieces : ∀ t, ∃ s, Represents (atomOrder O S t) s) :
    ∃ r, Represents (O.induced (Core O S)) r := by
  let r (t : Subtype S → Prop) := Classical.choose (pieces t)
  have ok (t : Subtype S → Prop) : Represents (atomOrder O S t) (r t) :=
    Classical.choose_spec (pieces t)
  let ⟨f,good,_⟩ := glueSeparated (O.induced (Core O S)) (profile O S)
    (fun _ _ ne => profileApart ne) r ok
  exact ⟨f,good⟩

end Fishbone

-- cuts/Fishbone/Bounded.lean
/- Whole rows above all earlier cuts, without choosing the spine. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P : Type u} {L : Type v} {O : Poset P} {n : Nat}
  {D E : P → Prop} {S : (P → Prop) → Prop}
  {r : Subtype (Core O S) → Subtype (Core O S)}

/-- Fiber at the very end of D. It may be empty when D has no bound
    for all predecessors. -/
def lastTag (O : Poset P) (S : (P → Prop) → Prop) (D : P → Prop)
    (d : Subtype S) : Prop := ¬ Before O d.val D

theorem Selected.lastMember (sel : Selected L O S) (inf : Fits Nat L) (d : S D)
    {x : P} (inside : D x) (above : ∀ E, Earlier O S D E → Upper O E x) :
    ∃ a : Subtype (Atom O S (lastTag O S D)), a.val.val = x := by
  have kept : Core O S x := by
    intro E e
    by_cases lt : Before O E D
    · exact Or.inr (above E ⟨e,lt⟩)
    exact Or.inl (sel.lower e d lt _ inside)
  refine ⟨⟨⟨x,kept⟩,?_⟩,rfl⟩
  apply funext
  intro e
  apply propext
  constructor
  · intro hit lt
    exact (sel.real _ e.property).avoids inf hit (above _ ⟨e.property,lt⟩)
  · intro notEarlier
    exact sel.lower e.property d notEarlier _ inside

theorem lastMemberInside (sel : Selected L O S) (inf : Fits Nat L) (d : S D)
    (a : Subtype (Atom O S (lastTag O S D))) : D a.val.val := by
  have same := congrFun a.property ⟨D,d⟩
  apply Eq.mpr same
  exact fun h => h.lt (sel.real _ d) inf ((subsets P).refl D)

theorem Selected.lastTail (sel : Selected L O S) (inf : Fits Nat L)
    (d : S D) (bound : HasBound O S D) (z : P) (dz : D z) :
    (∃ a : Subtype (Atom O S (lastTag O S D)), O.le z a.val.val) ∧
    ∃ V, Thick L (atomOrder O S (lastTag O S D)) V := by
  let ⟨v,dv,above⟩ := bound
  let ⟨b,db,vb,zb⟩ := (sel.real _ d).pair dv dz
  let ⟨U,th,sp⟩ := sel.real _ d
  let ⟨u,hu,bu⟩ := (sp b).mp db
  have keep (x : P) (hx : U x ∧ O.le u x) :
      ∃ a : Subtype (Atom O S (lastTag O S D)), a.val.val = x :=
    sel.lastMember inf d (sp.member hx.1)
      (fun E h => (above E h).up (O.trans vb (O.trans bu hx.2)))
  let ⟨a,eq⟩ := keep u ⟨hu,O.refl _⟩
  refine ⟨⟨a, ?_⟩, _, (th.cut hu).pull (atomEmbeds (lastTag O S D)) keep⟩
  rw [eq]
  exact O.trans zb bu

theorem Selected.boundedSupply (sel : Selected L O S) (w : WidthLE O n)
    (inf : Fits Nat L) (rep : Represents (O.induced (Core O S)) r)
    (d : S D) (bound : HasBound O S D) (z : P) (dz : D z) :
    Wide L (Whole r (fun a => D a.val ∧ O.le z a.val)) := by
  let ⟨⟨a,za⟩,tail⟩ := sel.lastTail inf d bound z dz
  let t := lastTag O S D
  have stays (x y : Subtype (Core O S)) (hx : Atom O S t x) (eq : r x = r y) :
      Atom O S t y := (sameProfile rep eq).symm.trans hx
  exact wholeRowsMeetingCone (w.induced _) inf rep (Atom O S t) stays
    (sel.atomCofinal t) tail (fun b => D b.val ∧ O.le z b.val)
    a (fun b ab => ⟨lastMemberInside sel inf d b, O.trans za ab⟩)

end Fishbone

-- cuts/Fishbone/Dense.lean
/- Dense colored cuts. No countable or separable topology required. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P : Type u} {L : Type v} {O : Poset P} {n : Nat}
  {E D A B G H J K : P → Prop} {S : (P → Prop) → Prop}
  {f : P → Fin n} {c : Fin n}

def Between (O : Poset P) (S : (P → Prop) → Prop) (E D J : P → Prop) : Prop :=
  S J ∧ Before O E J ∧ Before O J D

structure Band (O : Poset P) (S : (P → Prop) → Prop) (E D : P → Prop) : Prop where
  left : S E
  right : S D
  strict : Before O E D
  high : ¬ HasBound O S D
  interior : ∀ J, Between O S E D J → ¬ HasBound O S J

def DenseColor (L : Type v) (O : Poset P) (S : (P → Prop) → Prop)
    (E D : P → Prop) (f : P → Fin n) (c : Fin n) : Prop :=
  ∀ A B, Between O S E D A → Between O S E D B → Before O A B →
    ∃ J, Between O S A B J ∧ GeneratedIn L O f J c

theorem Between.nest (a : Between O S E D A) (b : Between O S E D B)
    (sel : Selected L O S) (j : Between O S A B J) : Between O S E D J :=
  ⟨j.1,a.2.1.trans j.2.1 (sel.real _ a.1),j.2.2.trans b.2.2 (sel.real _ b.1)⟩

theorem Band.entry (band : Band O S E D) (sel : Selected L O S) :
    ∃ K, Between O S E D K :=
  sel.interpolate band.high band.left band.strict

theorem Band.afterRight (band : Band O S E D) (sel : Selected L O S)
    (a : Between O S E D A) : ∃ B, Between O S E D B ∧ Before O A B := by
  let ⟨B,b,ab,bd⟩ := sel.interpolate band.high a.1 a.2.2
  exact ⟨B, ⟨b,a.2.1.trans ab (sel.real _ a.1),bd⟩,ab⟩

theorem Band.shrink (band : Band O S E D) (sel : Selected L O S)
    (a : Between O S E D A) (b : Between O S E D B)
    (ab : Before O A B) : Band O S A B :=
  ⟨a.1,b.1,ab,band.interior _ b,fun _ j => band.interior _ (a.nest b sel j)⟩

/-- Repeatedly shrink to a gap in the first remaining color. When no
    such gap exists that color is dense. Every band is nonempty. -/
theorem Band.window (band : Band O S E D) (sel : Selected L O S) (inf : Fits Nat L)
    (f : P → Fin n) :
    ∃ A B, Band O S A B ∧ (subsets P).le E A ∧ (subsets P).le B D ∧
      ∃ c, DenseColor L O S A B f c := by
  have go (cs : List (Fin n)) (X Y : P → Prop) (h : Band O S X Y)
      (cover : ∀ J, Between O S X Y J → ∃ i, i ∈ cs ∧ GeneratedIn L O f J i) :
      ∃ A B, Band O S A B ∧ (subsets P).le X A ∧ (subsets P).le B Y ∧
        ∃ c, DenseColor L O S A B f c := by
    induction cs generalizing X Y with
    | nil =>
      let ⟨J,j⟩ := h.entry sel
      let ⟨_,bad,_⟩ := cover J j
      cases bad
    | cons i cs ih =>
      by_cases all : DenseColor L O S X Y f i
      · exact ⟨X,Y,h,(subsets P).refl _,(subsets P).refl _,i,all⟩
      have gap : ∃ U V, Between O S X Y U ∧ Between O S X Y V ∧ Before O U V ∧
          ¬ ∃ J, Between O S U V J ∧ GeneratedIn L O f J i := by
        apply Classical.byContradiction
        intro none
        exact all (fun U V u v uv => Classical.byContradiction (fun no =>
          none ⟨U,V,u,v,uv,no⟩))
      let ⟨U,V,u,v,uv,empty⟩ := gap
      have rest (J : P → Prop) (j : Between O S U V J) :
          ∃ k, k ∈ cs ∧ GeneratedIn L O f J k := by
        let ⟨k,mem,yes⟩ := cover J (u.nest v sel j)
        cases mem with
        | head => exact False.elim (empty ⟨J,j,yes⟩)
        | tail _ rest => exact ⟨k,rest,yes⟩
      let ⟨A,B,b,ua,bv,dense⟩ := ih U V (h.shrink sel u v uv) rest
      exact ⟨A,B,b,(subsets P).trans (u.2.1.incl (sel.real _ u.1)) ua,
        (subsets P).trans bv (v.2.2.incl (sel.real _ h.right)),dense⟩
  let ⟨xs,listed⟩ := finListing n
  apply go xs E D band
  intro J j
  let ⟨k,g⟩ := (sel.real _ j.1).color inf f (finListing n)
  exact ⟨k,listed _,g⟩

theorem DenseColor.pair (dense : DenseColor L O S E D f c)
    (sel : Selected L O S) (band : Band O S E D) :
    ∃ G H, Between O S E D G ∧ Between O S E D H ∧
      Before O G H ∧ GeneratedIn L O f H c := by
  let ⟨G,g⟩ := band.entry sel
  let ⟨A,a,ga⟩ := band.afterRight sel g
  let ⟨H,j,gen⟩ := dense _ _ g a ga
  exact ⟨G,H,g,g.nest a sel j,j.2.1,gen⟩

/-- For an intermediate J, any prescribed y in J is already in
    a generator of the dense color strictly between G and J. -/
theorem DenseColor.cover (dense : DenseColor L O S E D f c)
    (sel : Selected L O S) (w : WidthLE O n) (inf : Fits Nat L)
    (band : Band O S E D) (g : Between O S E D G) (j : Between O S E D J)
    (gj : Before O G J) {y : P} (jy : J y) :
    ∃ F, Between O S G J F ∧ GeneratedIn L O f F c ∧ F y := by
  have all : EndUnion (Earlier O S J) y :=
    Eq.mp (congrArg (fun B => B y) (sel.unionEq w inf j.1 (band.interior _ j))) jy
  let ⟨K,⟨k,kj⟩,ky⟩ := all
  by_cases gk : Before O G K
  · have kk : Between O S G J K := ⟨k,gk,kj⟩
    let ⟨F,h,gen⟩ := dense _ _ (g.nest j sel kk) j kj
    exact ⟨F,⟨h.1,gk.trans h.2.1 (sel.real _ k),h.2.2⟩,gen,
      h.2.1.incl (sel.real _ h.1) y ky⟩
  · let ⟨F,h,gen⟩ := dense _ _ g j gj
    exact ⟨F,h,gen,h.2.1.incl (sel.real _ h.1) y (sel.lower g.1 k gk y ky)⟩

/-- A point of the generator color in H above G is retained. No
    assertion is made that every point of H is retained. -/
theorem DenseColor.retains (dense : DenseColor L O S E D f c)
    (sel : Selected L O S) (w : WidthLE O n) (inf : Fits Nat L)
    (paint : Colors O f) (band : Band O S E D)
    (g : Between O S E D G) (h : Between O S E D H)
    {x : P} (gx : Upper O G x) (inside : H x) (tag : f x = c) : Core O S x := by
  intro J j
  by_cases jx : J x
  · exact Or.inl jx
  apply Or.inr
  by_cases gj : Before O G J
  · have jh : Before O J H := Classical.byContradiction (fun no =>
      jx (sel.lower j h.1 no x inside))
    have jj : Between O S E D J := g.nest h sel ⟨j,gj,jh⟩
    intro y jy
    let ⟨F,k,gen,fy⟩ := dense.cover sel w inf band g jj gj jy
    have outside : ¬ F x := fun fx => jx (k.2.2.incl (sel.real _ j) x fx)
    exact gen.upper paint tag outside y fy
  · exact fun y jy => gx y (sel.lower g.1 j gj y jy)

end Fishbone

-- cuts/Fishbone/WholeCuts.lean
/- Whole rows for any selected cut and reinsertion at every scale. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {P : Type u} {L : Type v} {B : Type w} {O : Poset P} {n : Nat}
  {E D : P → Prop} {S : (P → Prop) → Prop}
  {r : Subtype (Core O S) → Subtype (Core O S)}
  {f : P → Fin n} {c : Fin n}

/-- An entire monochromatic tail is retained in the band. Every
    representative occupied along it gives a *whole* suitable row, even
    when the representation was chosen without reference to the band. -/
theorem DenseColor.supply (dense : DenseColor L O S E D f c)
    (sel : Selected L O S) (w : WidthLE O n) (inf : Fits Nat L)
    (paint : Colors O f) (band : Band O S E D)
    (rep : Represents (O.induced (Core O S)) r)
    (z : P) (ez : E z) : Wide L (Whole r (fun a => D a.val ∧ O.le z a.val)) := by
  let ⟨G,H,g,h,gh,U,th,sp,tag⟩ := dense.pair sel band
  let ⟨v,hv,gv⟩ := gh
  let ⟨u,hu,vu⟩ := (sp _).mp hv
  have above (x : P) (hx : U x ∧ O.le u x) : Upper O G x :=
    gv.up (O.trans vu hx.2)
  have keep (x : P) (hx : U x ∧ O.le u x) :
      ∃ a : Subtype (Core O S), a.val = x :=
    ⟨⟨x,dense.retains sel w inf paint band g h (above x hx) (sp.member hx.1)
      (tag _ hx.1)⟩,rfl⟩
  have large := (th.tail u hu).pull (@Subtype.val P (Core O S)) keep
  let A (x : Subtype (Core O S)) := U x.val
  have chain : IsChain (O.induced (Core O S)) A := fun _ _ a b => th.chain _ _ a b
  apply rep.rowsFromChain chain
  apply large.mono
  intro x hx
  refine ⟨hx.1,?_⟩
  intro y same
  have inH := sameMembership rep same.symm h.1 (sp.member hx.1)
  have notG : ¬ G y.val := fun gy =>
    (sel.real _ g.1).avoids inf (sameMembership rep same g.1 gy) (above _ hx)
  have gz := g.2.1.incl (sel.real _ g.1) _ ez
  refine ⟨h.2.2.incl (sel.real _ band.right) _ inH,?_⟩
  cases y.property _ g.1 with
  | inl gy => exact False.elim (notG gy)
  | inr top => exact top _ gz

/-- Whole-row lemma. The representation on the core is arbitrary.
    In particular no bound on the number of selected cuts is needed. -/
theorem Selected.supply (sel : Selected L O S) (w : WidthLE O n) (inf : Fits Nat L)
    (rep : Represents (O.induced (Core O S)) r) (d : S D)
    (z : P) (dz : D z) : Wide L (Whole r (fun a => D a.val ∧ O.le z a.val)) := by
  by_cases bound : HasBound O S D
  · exact sel.boundedSupply w inf rep d bound z dz
  have all : EndUnion (Earlier O S D) z :=
    Eq.mp (congrArg (fun X => X z) (sel.unionEq w inf d bound)) dz
  let ⟨E,⟨e,ed⟩,ez⟩ := all
  by_cases some : ∃ G, Between O S E D G ∧ HasBound O S G
  · let ⟨G,g,bg⟩ := some
    have gz := g.2.1.incl (sel.real _ g.1) _ ez
    have enough := sel.boundedSupply w inf rep g.1 bg z gz
    exact enough.mono (fun _ h a ha =>
      ⟨g.2.2.incl (sel.real _ d) a.val (h a ha).1,(h a ha).2⟩)
  have band : Band O S E D := ⟨e,d,ed,bound,fun G g bg => some ⟨G,g,bg⟩⟩
  let ⟨paint,colors⟩ := w.colors
  let ⟨A,F,inner,ea,fd,_,dense⟩ := band.window sel inf paint
  have enough := dense.supply sel w inf colors inner rep z (ea _ ez)
  exact enough.mono (fun _ h a ha => ⟨fd a.val (h a ha).1,(h a ha).2⟩)

/-- Restoration with arbitrarily many selected cuts and a scale-bounded
    list of protected pairs (selected cut, lower bound). Only the number
    of discarded points, not the size of P, has to fit the scale. -/
theorem Selected.restore (sel : Selected L O S) (w : WidthLE O n) (inf : Fits Nat L)
    (rep : Represents (O.induced (Core O S)) r)
    (points : Fits {x : P // ¬ Core O S x} L)
    (requests : Fits B L) (marks : B → Subtype S) (floor : B → P)
    (inside : ∀ b, (marks b).val (floor b)) :
    ∃ s : P → P, Represents O s ∧
      (∀ a : Subtype (Core O S), s a.val = (r a).val) ∧
      (∀ z : P, Fixed s z ↔ ∃ a : Subtype (Core O S), a.val = z ∧ Fixed r a) ∧
      (∀ b, Wide L (Whole s (fun a => (marks b).val a ∧ O.le (floor b) a))) := by
  have lost (x : {x : P // ¬ Core O S x}) :
      ∃ i : Subtype S, ¬ i.val x.val ∧ ¬ ∀ z, i.val z → O.le z x.val := by
    apply Classical.byContradiction
    intro none
    apply x.property
    intro D d
    by_cases yes : D x.val
    · exact Or.inl yes
    exact Or.inr (Classical.byContradiction (fun notTop => none ⟨⟨D,d⟩,yes,notTop⟩))
  exact restoreAtCuts rep inf points requests (@Subtype.val (P → Prop) S)
    (fun d _ _ h hi => (sel.real _ d.property).down h hi) lost
    (fun i z hz => sel.supply w inf rep i.property z hz) marks floor inside

theorem Selected.reduce (sel : Selected L O S) (w : WidthLE O n) (inf : Fits Nat L)
    (points : Fits P L) (pieces : ∀ t, ∃ s, Represents (atomOrder O S t) s) :
    ∃ s, Represents O s := by
  let ⟨r,rep⟩ := glueAtoms pieces
  have none : Fits Empty L := ⟨(fun i => by cases i),(fun i => by cases i)⟩
  let ⟨s,ok,_⟩ := sel.restore w inf rep (points.restrict _) none
    (fun b => by cases b) (fun b => by cases b) (fun b => by cases b)
  exact ⟨s,ok⟩

end Fishbone

-- cuts/Fishbone/TwoPass.lean
/- The structural reduction, assembled twice without inheriting
   arbitrary row reservations from one pass to the next. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P : Type u} {L : Type v} {O : Poset P} {n : Nat}
  {S : (P → Prop) → Prop}

def SelectionAt (L : Type v) (n : Nat) : Prop :=
  ∀ (Q : Type u) (R : Poset Q), WidthLE R n → ∃ F, Selected L R F

def InnerAt (L : Type v) (n : Nat) : Prop :=
  ∀ (Q : Type u) (R : Poset Q), WidthLE R n → Fits Q L → SmallInner L R →
    ∃ r, Represents R r

theorem GreedyAt.selection (greedy : GreedyAt.{u} n) (inf : Fits Nat L) :
    SelectionAt.{u,v} L n :=
  fun _ _ w => selectEnds w inf greedy

theorem Fits.atom (fit : Fits P L) (O : Poset P)
    (S : (P → Prop) → Prop) (t : Subtype S → Prop) :
    Fits (Subtype (Atom O S t)) L :=
  (fit.restrict (Core O S)).restrict (Atom O S t)

theorem WidthLE.atom (width : WidthLE O n)
    (S : (P → Prop) → Prop) (t : Subtype S → Prop) :
    WidthLE (atomOrder O S t) n :=
  (width.induced (Core O S)).induced (Atom O S t)

theorem Embeds.dual {Q : Type u} {R : Poset Q} {j : Q → P}
    (h : Embeds R O j) : Embeds R.dual O.dual j :=
  ⟨h.sep,fun a b => h.rel b a⟩

theorem reduceFalling (inf : Fits Nat L) (width : WidthLE O n) (fit : Fits P L)
    (selection : SelectionAt.{u,v} L n) (inner : InnerAt.{u,v} L n)
    (rise : ThickCofinal L O) : ∃ r, Represents O r := by
  let ⟨F,sel⟩ := selection P O.dual width.dual
  have pieces (t : Subtype F → Prop) : ∃ s, Represents (atomOrder O.dual F t) s := by
    let Z := atomOrder O.dual F t
    have dw : WidthLE Z.dual n := (width.dual.atom F t).dual
    have up : ThickCofinal L Z.dual := rise.pull (atomEmbeds (O := O.dual) t).dual
    have down : ThickCofinal L Z := sel.atomCofinal t
    let ⟨s,ok⟩ := inner _ Z.dual dw (fit.atom O.dual F t) (innerSmall inf dw up down)
    exact ⟨s,ok.dual⟩
  let ⟨r,rep⟩ := sel.reduce width.dual inf fit pieces
  exact ⟨r,rep.dual⟩

/-- Every bounded-width problem of size at most L reduces to the
    small-inner case at L and selection of cuts at L. Neither of these
    two remaining obligations is hidden behind an unproved axiom. -/
theorem structuralReduction (inf : Fits Nat L) (width : WidthLE O n) (fit : Fits P L)
    (selection : SelectionAt.{u,v} L n) (inner : InnerAt.{u,v} L n) :
    ∃ r, Represents O r := by
  let ⟨S,sel⟩ := selection P O width
  apply sel.reduce width inf fit
  intro t
  exact reduceFalling inf (width.atom S t) (fit.atom O S t) selection inner (sel.atomCofinal t)

/-- At the countable scale local compactness fully discharges the
    inner obligation. Only end selection remains in this implication. -/
theorem countableFromSelection (width : WidthLE O n) (fit : Fits P Nat)
    (selection : SelectionAt.{u,0} Nat n) : HasSpine O := by
  have inf : Fits Nat Nat := ⟨fun x => x, fun _ _ eq => eq⟩
  have inner : InnerAt.{u,0} Nat n := fun _ R _ _ h => localRepresentatives R h.local
  exact (representatives_iff_spine O).mp (structuralReduction inf width fit selection inner)

theorem countableFromGreedy (width : WidthLE O n) (fit : Fits P Nat)
    (greedy : GreedyAt.{u} n) : HasSpine O :=
  countableFromSelection width fit
    (greedy.selection (L := Nat) ⟨fun x => x, fun _ _ eq => eq⟩)

end Fishbone

-- greedy/Fishbone/GreedyBase.lean
/- Left-greedy chains: intervals, concatenation and increasing unions. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P : Type u} {O T : Poset P} {A B V K : P → Prop}

structure ExtendsLine (O T : Poset P) : Prop where
  ext : ∀ x y, O.le x y → T.le x y
  total : ∀ x y, T.le x y ∨ T.le y x

def EarlierAt (T : Poset P) (x y : P) := ¬ T.le y x

theorem ExtendsLine.le (line : ExtendsLine O T) {x y : P} (h : EarlierAt T x y) :
    T.le x y := Or.elim (line.total x y) (fun hy => hy) (fun back => False.elim (h back))

theorem EarlierAt.weakenLeft {x y z : P} (later : EarlierAt T y z) (le : T.le x y) :
    EarlierAt T x z := fun zx => later (T.trans zx le)

theorem EarlierAt.weakenRight {x y z : P} (earlier : EarlierAt T x y) (le : T.le y z) :
    EarlierAt T x z := fun zx => earlier (T.trans le zx)

def Box (T : Poset P) (x y z : P) : Prop := T.le x z ∧ T.le z y

def ConvexIn (T : Poset P) (A : P → Prop) : Prop :=
  ∀ x y z, A x → A z → T.le x y → T.le y z → A y

structure UpIn (O : Poset P) (A V : P → Prop) : Prop where
  sub : ∀ x, V x → A x
  up : ∀ x y, V x → A y → O.le x y → V y

def Account (O T : Poset P) (K : P → Prop) (y : P) : Prop :=
  K y ∨ ∃ x, K x ∧ T.le x y ∧ Incomp O x y

structure Chosen (O T : Poset P) (V K : P → Prop) : Prop where
  sub : ∀ x, K x → V x
  chain : IsChain O K
  covers : ∀ y, V y → Account O T K y

def Region (O T : Poset P) (A : P → Prop) : Prop :=
  ∀ V, UpIn O A V → ∃ K, Chosen O T V K

theorem Account.mono {D : P → Prop} {y : P} (yes : Account O T K y)
    (sub : ∀ x, K x → D x) : Account O T D y := by
  cases yes with
  | inl ky => exact Or.inl (sub y ky)
  | inr h =>
    let ⟨x,kx,xy,bad⟩ := h
    exact Or.inr ⟨x,sub x kx,xy,bad⟩

theorem Chosen.has (good : Chosen O T V K) {y : P} (h : V y) : ∃ x, K x := by
  cases good.covers _ h with
  | inl ky => exact ⟨y,ky⟩
  | inr miss =>
    let ⟨x,hx,_⟩ := miss
    exact ⟨x,hx⟩

theorem Chosen.monotone (good : Chosen O T V K) (line : ExtendsLine O T)
    {x y : P} (kx : K x) (ky : K y) (le : T.le x y) : O.le x y := by
  cases good.chain _ _ kx ky with
  | inl xy => exact xy
  | inr yx =>
    have eq := T.antisymm le (line.ext _ _ yx)
    exact eq ▸ O.refl _

theorem Region.empty (empty : ∀ x, ¬ A x) : Region O T A :=
  fun W up => ⟨W,fun _ h => h,fun x _ h => False.elim (empty x (up.sub x h)),
    fun _ h => Or.inl h⟩

theorem Region.singleton (O T : Poset P) (x : P) : Region O T (Box T x x) := by
  intro W up
  have only (y : P) (hy : W y) := T.antisymm (up.sub y hy).2 (up.sub y hy).1
  refine ⟨W,fun _ h => h,?_,fun _ h => Or.inl h⟩
  intro y z hy hz
  have eq := (only y hy).trans (only z hz).symm
  exact Or.inl (eq ▸ O.refl _)

/-- Goodness is already hereditary for convex subintervals: extend the
    up-set to its ambient upward closure and restrict the answer back. -/
theorem Region.restrict (good : Region O T A) (line : ExtendsLine O T)
    (sub : ∀ x, B x → A x) (conv : ConvexIn T B) : Region O T B := by
  intro W up
  let J (y : P) := A y ∧ ∃ x, W x ∧ O.le x y
  have rise : UpIn O A J := by
    refine ⟨fun _ h => h.1,?_⟩
    intro x y hx ay xy
    let ⟨v,hv,vx⟩ := hx.2
    exact ⟨ay,v,hv,O.trans vx xy⟩
  let ⟨R,ok⟩ := good J rise
  refine ⟨fun x => R x ∧ W x,fun _ h => h.2,
    fun _ _ hx hy => ok.chain _ _ hx.1 hy.1,?_⟩
  intro y hy
  cases ok.covers y ⟨sub _ (up.sub _ hy),y,hy,O.refl _⟩ with
  | inl ry => exact Or.inl ⟨ry,hy⟩
  | inr miss =>
    let ⟨x,rx,xy,bad⟩ := miss
    let ⟨z,wz,zx⟩ := (ok.sub _ rx).2
    have bx := conv z x y (up.sub _ wz) (up.sub _ hy) (line.ext _ _ zx) xy
    exact Or.inr ⟨x,⟨rx,up.up z x wz bx zx⟩,xy,bad⟩

theorem boxConvex (T : Poset P) (x y : P) : ConvexIn T (Box T x y) :=
  fun _ _ _ a b ac cb => ⟨T.trans a.1 ac,T.trans cb b.2⟩

theorem Region.box (good : Region O T A) (line : ExtendsLine O T)
    {x y : P} (inside : ∀ z, Box T x y z → A z) : Region O T (Box T x y) :=
  good.restrict line inside (boxConvex T x y)

theorem failedUpper (line : ExtendsLine O T) (y : P)
    (before : ∀ x, K x → EarlierAt T x y) (fails : ¬ Upper O K y) :
    Account O T K y := by
  apply Or.inr
  apply Classical.byContradiction
  intro none
  exact fails (fun x hx => Classical.byContradiction (fun no =>
    none ⟨x,hx,line.le (before x hx),no,fun yx => before x hx (line.ext _ _ yx)⟩))

theorem joinChosen {R U : P → Prop} (left : IsChain O K)
    (right : IsChain O R) (above : ∀ x, R x → Upper O K x)
    (both : ∀ x, U x ↔ K x ∨ R x) : IsChain O U := by
  intro x y hx hy
  cases (both _).mp hx with
  | inl kx =>
    cases (both _).mp hy with
    | inl ky => exact left _ _ kx ky
    | inr ry => exact Or.inl (above y ry x kx)
  | inr rx =>
    cases (both _).mp hy with
    | inl ky => exact Or.inr (above x rx y ky)
    | inr ry => exact right _ _ rx ry

theorem Region.join {D : P → Prop} (first : Region O T A) (second : Region O T B)
    (line : ExtendsLine O T) (split : ∀ x, D x ↔ A x ∨ B x)
    (early : ∀ x y, A x → B y → EarlierAt T x y) : Region O T D := by
  intro W up
  let X (x : P) := W x ∧ A x
  have rise : UpIn O A X := ⟨fun _ h => h.2, fun x y hx ay le =>
    ⟨up.up x y hx.1 ((split _).mpr (Or.inl ay)) le, ay⟩⟩
  let ⟨R,ok⟩ := first X rise
  let Y (x : P) := W x ∧ B x ∧ Upper O R x
  have rise' : UpIn O B Y := ⟨fun _ h => h.2.1, fun x y hx by' le =>
    ⟨up.up x y hx.1 ((split _).mpr (Or.inr by')) le, by', hx.2.2.up le⟩⟩
  let ⟨U,valid⟩ := second Y rise'
  let M (x : P) := R x ∨ U x
  have sub (x : P) (h : M x) : W x := Or.elim h
    (fun r => (ok.sub x r).1) (fun t => (valid.sub x t).1)
  refine ⟨M,sub,joinChosen ok.chain valid.chain (fun _ h => (valid.sub _ h).2.2)
    (fun _ => Iff.rfl),?_⟩
  intro y hy
  cases (split _).mp (up.sub y hy) with
  | inl ay => exact (ok.covers _ ⟨hy,ay⟩).mono (fun _ h => Or.inl h)
  | inr by' =>
    by_cases yes : Upper O R y
    · exact (valid.covers _ ⟨hy,by',yes⟩).mono (fun _ h => Or.inr h)
    exact (failedUpper line y (fun x h => early x y (ok.sub x h).2 by') yes).mono
      (fun _ h => Or.inl h)

/-- Extend a compatible chain across any known good initial segment.
    Maximality is on actual choices, not just their downward closures. -/
theorem Region.fromStarts (line : ExtendsLine O T)
    (starts : ∀ y, A y → Region O T (fun x => A x ∧ T.le x y)) :
    Region O T A := by
  intro W up
  let valid (R : P → Prop) := (∀ x, R x → W x) ∧ IsChain O R ∧
    ∀ x y, R x → W y → T.le y x → Account O T R y
  have closed (F : (P → Prop) → Prop) (nested : Maximal.Nested F)
      (each : ∀ R, F R → valid R) : valid (Maximal.UnionOf F) := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      let ⟨R,hR,rx⟩ := hx
      exact (each _ hR).1 _ rx
    · intro x y hx hy
      let ⟨R,hR,rx⟩ := hx
      let ⟨U,hU,uy⟩ := hy
      cases nested _ _ hR hU with
      | inl ru => exact (each _ hU).2.1 _ _ (ru _ rx) uy
      | inr ur => exact (each _ hR).2.1 _ _ rx (ur _ uy)
    · intro x y hx hy yx
      let ⟨R,hR,rx⟩ := hx
      exact ((each _ hR).2.2 _ _ rx hy yx).mono (fun _ h => ⟨R,hR,h⟩)
  let ⟨R,ok,maximal⟩ := Maximal.existsMaximal valid closed
  refine ⟨R,ok.1,ok.2.1,?_⟩
  intro y hy
  apply Classical.byContradiction
  intro miss
  have past (x : P) (rx : R x) : EarlierAt T x y :=
    fun yx => miss (ok.2.2 _ _ rx hy yx)
  have above : Upper O R y := Classical.byContradiction (fun fails =>
    miss (failedUpper line y past fails))
  let B (x : P) := A x ∧ T.le x y
  let J (x : P) := W x ∧ T.le x y ∧ Upper O R x ∧ ∀ a, R a → EarlierAt T a x
  have raise : UpIn O B J := by
    refine ⟨fun _ h => ⟨up.sub _ h.1,h.2.1⟩,?_⟩
    intro x z hx bz xz
    exact ⟨up.up x z hx.1 bz.1 xz,bz.2,hx.2.2.1.up xz,
      fun a ra => (hx.2.2.2 a ra).weakenRight (line.ext _ _ xz)⟩
  let ⟨U,chosen⟩ := starts y (up.sub _ hy) J raise
  let M (x : P) := R x ∨ U x
  have all (x : P) (hx : J x) := chosen.covers _ hx
  have good : valid M := by
    refine ⟨fun x h => Or.elim h (ok.1 x) (fun g => (chosen.sub x g).1),
      joinChosen ok.2.1 chosen.chain (fun _ h => (chosen.sub _ h).2.2.1)
      (fun _ => Iff.rfl), ?_⟩
    intro x z hx wz zx
    have first (a : P) (ra : R a) (za : T.le z a) : Account O T M z :=
      (ok.2.2 _ _ ra wz za).mono (fun _ h => Or.inl h)
    cases hx with
    | inl rx => exact first x rx zx
    | inr ux =>
      by_cases earlier : ∀ a, R a → EarlierAt T a z
      · by_cases top : Upper O R z
        · have zy := T.trans zx (chosen.sub _ ux).2.1
          exact (all z ⟨wz,zy,top,earlier⟩).mono (fun _ h => Or.inr h)
        exact (failedUpper line z earlier top).mono (fun _ h => Or.inl h)
      · exact Classical.byContradiction (fun no => earlier (fun a ra za => no (first a ra za)))
  let ⟨a,ua⟩ := chosen.has (y := y) ⟨hy,T.refl _,above,past⟩
  have ra := maximal M good (fun _ h => Or.inl h) _ (Or.inr ua)
  exact (chosen.sub _ ua).2.2.2 a ra (T.refl a)

end Fishbone

-- greedy/Fishbone/ColorState.lean
/- Finite codes for downward closures of genuine greedy prefixes. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P : Type u} {O T : Poset P} {A V K : P → Prop} {n : Nat}
  {f : P → Fin n} {b : P → P}

/-- Each block starts at its index. Every nonempty collection of
    occupied blocks has a last member; there need not be a first one. -/
structure ReverseIndex (T : Poset P) (A : P → Prop) (b : P → P) : Prop where
  base : ∀ x, A x → A (b x)
  lo : ∀ x, A x → T.le (b x) x
  mono : ∀ x y, A x → A y → T.le x y → T.le (b x) (b y)
  last : ∀ U : P → Prop, (∀ x, U x → A x) → (∃ x, U x) →
    ∃ x, U x ∧ ∀ y, U y → T.le (b y) (b x)

theorem reverseIndex (line : ExtendsLine O T) (A : P → Prop) :
    ∃ b, ReverseIndex T A b := by
  let ⟨R,ranks⟩ := existsRanks P
  let candidates (x y : P) := A y ∧ T.le y x
  have step (x : P) : ∃ y, A x → candidates x y ∧ ∀ z, R z y → ¬ candidates x z := by
    by_cases yes : A x
    · let ⟨y,ok⟩ := firstWitness ranks.1 (candidates x) ⟨x,yes,T.refl _⟩
      exact ⟨y,fun _ => ok⟩
    exact ⟨x,fun h => False.elim (yes h)⟩
  let idx (x : P) := Classical.choose (step x)
  have given (x : P) (ax : A x) :
      candidates x (idx x) ∧ ∀ z, R z (idx x) → ¬ candidates x z :=
    Classical.choose_spec (step x) ax
  have strict (x y : P) (ax : A x) (ay : A y)
      (neq : idx x ≠ idx y) (cmp : T.le (idx x) (idx y)) : R (idx y) (idx x) := by
    cases ranks.2 _ _ neq with
    | inr ok => exact ok
    | inl back =>
      exact False.elim ((given y ay).2 _ back
        ⟨(given x ax).1.1,T.trans cmp (given y ay).1.2⟩)
  refine ⟨idx,fun x ax => (given x ax).1.1,fun x ax => (given x ax).1.2,?_,?_⟩
  · intro x y ax ay xy
    cases line.total (idx x) (idx y) with
    | inl ok => exact ok
    | inr back =>
      by_cases eq : idx x = idx y
      · exact eq ▸ T.refl _
      have before := strict y x ay ax (fun h => eq h.symm) back
      exact False.elim ((given y ay).2 _ before ⟨(given x ax).1.1,
        T.trans (given x ax).1.2 xy⟩)
  · intro U sub seed
    let ⟨a,ha⟩ := seed
    let S := Image idx U
    let ⟨_,⟨x,hx,eq⟩,first⟩ := firstWitness ranks.1 S ⟨idx a,a,ha,rfl⟩
    refine ⟨x,hx,?_⟩
    intro y hy
    cases line.total (idx y) (idx x) with
    | inl le => exact le
    | inr ge =>
      by_cases same : idx x = idx y
      · exact same ▸ T.refl _
      have earlier := strict x y (sub _ hx) (sub _ hy) same ge
      exact False.elim (first (idx y) (eq ▸ earlier) ⟨y,hy,rfl⟩)

def Span (O : Poset P) (A : P → Prop) (x : P) : Prop :=
  ∃ y, A y ∧ O.le x y

def ColorState (O : Poset P) (A : P → Prop) (f : P → Fin n)
    (J : P → Prop) : Option (Fin n) → P → Prop
  | none => fun _ => False
  | some i => Span O (fun y => A y ∧ J y ∧ f y = i)

/-- At any prefix, the actual downward closure is either empty or the
    downward closure of *all* occurrences of one color in that prefix.
    The up-set need not contain earlier points of the same color. -/
theorem Chosen.code (ok : Chosen O T V K) (paint : Colors O f) (up : UpIn O A V)
    (J : P → Prop) (initial : ∀ x y, A x → A y → T.le x y → J y → J x) :
    ∃ c, ColorState O A f J c = Span O (fun x => K x ∧ J x) := by
  let U (x : P) := K x ∧ J x
  by_cases seed : ∃ x, U x
  · have chain : IsChain O U := fun _ _ a b => ok.chain _ _ a.1 b.1
    let ⟨c,all⟩ := cofinalClass chain seed (finListing n) (fun x i => f x = i)
      (fun x _ => ⟨f x,rfl⟩)
    have hit (y : P) (ay : A y) (jy : J y) (cy : f y = c) : Span O U y := by
      apply Classical.byContradiction
      intro outside
      have bound (x : P) (ux : U x) : O.le x y := by
        let ⟨z,uz,xz,cz⟩ := all _ ux
        cases paint _ _ (cz.trans cy.symm) with
        | inl zy => exact O.trans xz zy
        | inr yz => exact False.elim (outside ⟨z,uz,yz⟩)
      let ⟨a,ha⟩ := seed
      have vy := up.up a y (ok.sub _ ha.1) ay (bound _ ha)
      cases ok.covers _ vy with
      | inl ky => exact outside ⟨y,⟨ky,jy⟩,O.refl _⟩
      | inr miss =>
        let ⟨x,kx,xy,bad⟩ := miss
        exact bad.1 (bound _ ⟨kx,initial x y (up.sub _ (ok.sub _ kx)) ay xy jy⟩)
    refine ⟨some c,?_⟩
    apply funext
    intro x
    apply propext
    constructor
    · intro h
      let ⟨y,⟨ay,jy,cy⟩,xy⟩ := h
      let ⟨z,uz,yz⟩ := hit y ay jy cy
      exact ⟨z,uz,O.trans xy yz⟩
    · intro h
      let ⟨y,uy,xy⟩ := h
      let ⟨z,uz,yz,cz⟩ := all _ uy
      exact ⟨z,⟨up.sub _ (ok.sub _ uz.1),uz.2,cz⟩,O.trans xy yz⟩
  · refine ⟨none,?_⟩
    apply funext
    intro x
    apply propext
    refine ⟨fun h => False.elim h,?_⟩
    intro h
    let ⟨z,hz,_⟩ := h
    exact seed ⟨z,hz⟩

def Side (T : Poset P) (b : P → P) (i : P) (past : Bool) (x : P) : Prop :=
  if past then EarlierAt T (b x) i else T.le (b x) i

theorem Side.initial (rev : ReverseIndex T A b) (i : P) (past : Bool)
    (x y : P) (ax : A x) (ay : A y) (le : T.le x y) (jy : Side T b i past y) :
    Side T b i past x := by
  have cmp := rev.mono _ _ ax ay le
  cases past with
  | false => exact T.trans cmp jy
  | true => exact EarlierAt.weakenLeft jy cmp

def RealCut (O T : Poset P) (A : P → Prop) (b : P → P) (f : P → Fin n)
    (state : P × Bool → Option (Fin n)) (i : P) (K : P → Prop) : Prop :=
  ∀ t, ColorState O A f (Side T b i t) (state (i,t)) =
    Span O (fun x => K x ∧ Side T b i t x)

def LocalChoice (O T : Poset P) (A W : P → Prop) (i j : P) (K : P → Prop) : Prop :=
  ∃ a, A a ∧ T.le a i ∧ T.le a j ∧ Chosen O T (fun x => W x ∧ T.le a x) K

def Consistent (O T : Poset P) (A W : P → Prop) (b : P → P) (f : P → Fin n)
    (i j : P) (state : P × Bool → Option (Fin n)) : Prop :=
  A i → A j → ∃ K, LocalChoice O T A W i j K ∧
    RealCut O T A b f state i K ∧ RealCut O T A b f state j K

theorem commonFloor (line : ExtendsLine O T) (seed : ∃ a, A a) (cs : List (P × P)) :
    ∃ a, A a ∧ ∀ q, q ∈ cs → A q.1 → A q.2 → T.le a q.1 ∧ T.le a q.2 := by
  induction cs with
  | nil =>
    let ⟨a,ha⟩ := seed
    exact ⟨a,ha,fun _ mem => by cases mem⟩
  | cons p cs ih =>
    let ⟨a,ha,rest⟩ := ih
    have pair (x y : P) (hx : A x) (hy : A y) :
        ∃ z, A z ∧ T.le z x ∧ T.le z y := by
      cases line.total x y with
      | inl le => exact ⟨x,hx,T.refl _,le⟩
      | inr ge => exact ⟨y,hy,ge,T.refl _⟩
    have pick : ∃ z, A z ∧ T.le z a ∧ (A p.1 → A p.2 → T.le z p.1 ∧ T.le z p.2) := by
      by_cases both : A p.1 ∧ A p.2
      · let ⟨y,hy,yi,yj⟩ := pair _ _ both.1 both.2
        let ⟨z,hz,za,zy⟩ := pair _ _ ha hy
        exact ⟨z,hz,za,fun _ _ => ⟨T.trans zy yi,T.trans zy yj⟩⟩
      exact ⟨a,ha,T.refl _,fun i j => False.elim (both ⟨i,j⟩)⟩
    let ⟨z,hz,za,ok⟩ := pick
    refine ⟨z,hz,?_⟩
    intro q mem
    cases mem with
    | head => exact ok
    | tail _ h =>
      intro i j
      let ⟨ai,aj⟩ := rest _ h i j
      exact ⟨T.trans za ai,T.trans za aj⟩

theorem finiteOption (n : Nat) : HasListing (Option (Fin n)) := by
  let ⟨xs,cover⟩ := finListing n
  refine ⟨none :: xs.map some,?_⟩
  intro v
  cases v with
  | none => exact List.Mem.head _
  | some i => exact List.Mem.tail _ (FiniteDomain.memMap some (cover i))

/-- Obtain pairwise witnesses simultaneously. Each finite constraint
    set is handled by one real greedy solution on a common final
    segment; only four finite-alphabet coordinates enter each test. -/
theorem reverseStates (line : ExtendsLine O T) (paint : Colors O f)
    (rev : ReverseIndex T A b) (seed : ∃ a, A a) (up : UpIn O A V)
    (tails : ∀ a, A a → Region O T (fun x => A x ∧ T.le a x)) :
    ∃ state, ∀ i j, Consistent O T A V b f i j state := by
  let ok (q : P × P) := Consistent O T A V b f q.1 q.2
  let D (_ : P × Bool) := Option (Fin n)
  have support (q : P × P) : ∃ xs : List (P × Bool), ∀ s t : P × Bool → Option (Fin n),
      (∀ i, i ∈ xs → s i = t i) → ok q s → ok q t := by
    let cut (x : P) := [(x,true),(x,false)]
    have mem (x : P) (k : Bool) : (x,k) ∈ cut x := by
      cases k with
      | true => exact List.Mem.head _
      | false => exact List.Mem.tail _ (List.Mem.head _)
    refine ⟨cut q.1 ++ cut q.2,?_⟩
    intro s t eq known hi hj
    let ⟨R,real,first,second⟩ := known hi hj
    refine ⟨R,real,?_,?_⟩
    · intro v
      rw [← eq _ (FiniteDomain.memLeft _ (mem q.1 v))]
      exact first v
    · intro v
      rw [← eq _ (FiniteDomain.memRight _ (mem q.2 v))]
      exact second v
  have sat (cs : List (P × P)) : ∃ s, ∀ q, q ∈ cs → ok q s := by
    let ⟨a,ha,below⟩ := commonFloor line seed cs
    let J (x : P) := V x ∧ T.le a x
    have rise : UpIn O A J := ⟨fun _ h => up.sub _ h.1,
      fun x y hx ay xy => ⟨up.up x y hx.1 ay xy,T.trans hx.2 (line.ext _ _ xy)⟩⟩
    have onTail : UpIn O (fun x => A x ∧ T.le a x) J :=
      ⟨fun _ h => ⟨rise.sub _ h,h.2⟩,fun x y hx ay xy => rise.up x y hx ay.1 xy⟩
    let ⟨R,good⟩ := tails _ ha J onTail
    let get (i : P × Bool) := good.code paint rise (Side T b i.1 i.2) (Side.initial rev _ _)
    let state (i : P × Bool) := Classical.choose (get i)
    have real (i : P) : RealCut O T A b f state i R :=
      fun v => Classical.choose_spec (get (i,v))
    refine ⟨state,?_⟩
    intro q mem hi hj
    let ⟨ai,aj⟩ := below q mem hi hj
    exact ⟨R,⟨a,ha,ai,aj,good⟩,real _,real _⟩
  let ⟨s,all⟩ := FiniteDomain.compact D ok (fun _ => finiteOption n) support sat
  exact ⟨s,fun i j => all (i,j)⟩

end Fishbone

-- greedy/Fishbone/Reverse.lean
/- From consistent finite codes to one genuine choice.
   The last occupied block below a cut eliminates ghost prefixes. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P : Type u} {O T : Poset P} {A V K U : P → Prop} {n : Nat}
  {f : P → Fin n} {b : P → P} {state : P × Bool → Option (Fin n)}

theorem RealCut.transfer {i : P} (k : RealCut O T A b f state i K)
    (r : RealCut O T A b f state i U) (t : Bool) {x : P} (hx : K x)
    (side : Side T b i t x) : ∃ y, U y ∧ Side T b i t y ∧ O.le x y := by
  have eq := (k t).symm.trans (r t)
  have h : Span O (fun z => U z ∧ Side T b i t z) x :=
    Eq.mp (congrFun eq x) ⟨x,⟨hx,side⟩,O.refl _⟩
  let ⟨y,hy,xy⟩ := h
  exact ⟨y,hy.1,hy.2,xy⟩

theorem LocalChoice.toV {i j x : P} (h : LocalChoice O T A V i j K)
    (hx : K x) : V x := by
  let ⟨_,_,_,_,good⟩ := h
  exact (good.sub _ hx).1

theorem LocalChoice.toA {i j x : P} (h : LocalChoice O T A V i j K)
    (up : UpIn O A V) (hx : K x) : A x := up.sub _ (h.toV hx)

theorem LocalChoice.monotone {i j x y : P} (h : LocalChoice O T A V i j K)
    (line : ExtendsLine O T) (hx : K x) (hy : K y) (le : T.le x y) : O.le x y := by
  let ⟨_,_,_,_,good⟩ := h
  exact good.monotone line hx hy le

theorem ReverseIndex.left (rev : ReverseIndex T A b)
    {x y : P} (ax : A x) (ay : A y) (lt : EarlierAt T (b x) (b y)) :
    EarlierAt T x y := fun back => lt (rev.mono _ _ ay ax back)

/-- Pairwise consistency carries an actual earlier selected point up to
    another actual selected point in the last occupied block before j. -/
theorem existingBefore (line : ExtendsLine O T) (rev : ReverseIndex T A b)
    (up : UpIn O A V) (all : ∀ i j, Consistent O T A V b f i j state)
    (own : P → P → Prop)
    (atBlock : ∀ i, A i → LocalChoice O T A V i i (own i) ∧
      RealCut O T A b f state i (own i))
    {x j : P} (aj : A j) (hx : own j x) (lt : EarlierAt T (b x) j) :
    ∃ v, A v ∧ own (b v) v ∧ EarlierAt T (b v) j ∧ O.le x v := by
  let ⟨ok,cut⟩ := atBlock j aj
  let D (z : P) := own j z ∧ EarlierAt T (b z) j
  have sub (z : P) (hz : D z) := ok.toA up hz.1
  let ⟨t,ht,last⟩ := rev.last D sub ⟨x,hx,lt⟩
  have atLast : ∃ w, own j w ∧ b w = b t ∧ O.le x w := by
    by_cases back : T.le (b t) (b x)
    · exact ⟨x,hx,T.antisymm (last _ ⟨hx,lt⟩) back,O.refl _⟩
    have xt := line.le (rev.left (ok.toA up hx) (sub _ ht) back)
    exact ⟨t,ht.1,rfl,ok.monotone line hx ht.1 xt⟩
  let ⟨w,hw,wt,xw⟩ := atLast
  have index := rev.base _ (sub _ ht)
  let ⟨R,real,near,far⟩ := all (b t) j index aj
  have wj : EarlierAt T (b w) j := wt.symm ▸ ht.2
  let ⟨z,rz,zj,wz⟩ := cut.transfer far true hw wj
  let ⟨y,hy,yj,zy⟩ := far.transfer cut true rz zj
  have az := real.toA up rz
  have zt := T.trans (rev.mono _ _ az (ok.toA up hy) (line.ext _ _ zy)) (last _ ⟨hy,yj⟩)
  let ⟨this,top⟩ := atBlock (b t) index
  let ⟨v,hv,vt,zv⟩ := near.transfer top false rz zt
  have av := this.toA up hv
  have wv := O.trans wz zv
  have tv : T.le (b t) (b v) := wt ▸ rev.mono _ _ (ok.toA up hw) av (line.ext _ _ wv)
  have vt' := T.antisymm tv vt
  exact ⟨v,av,vt' ▸ hv,vt' ▸ ht.2,O.trans xw wv⟩

theorem Region.fromTails (line : ExtendsLine O T) (paint : Colors O f)
    (tails : ∀ a, A a → Region O T (fun x => A x ∧ T.le a x)) : Region O T A := by
  by_cases seed : ∃ a, A a
  · intro W up
    let ⟨b,rev⟩ := reverseIndex line A
    let ⟨state,all⟩ := reverseStates line paint rev seed up tails
    have each (i : P) : ∃ R, A i → LocalChoice O T A W i i R ∧
        RealCut O T A b f state i R := by
      by_cases ai : A i
      · let ⟨R,good,cut,_⟩ := all i i ai ai
        exact ⟨R,fun _ => ⟨good,cut⟩⟩
      exact ⟨W,fun h => False.elim (ai h)⟩
    let own (i : P) := Classical.choose (each i)
    have atBlock (i : P) (ai : A i) : LocalChoice O T A W i i (own i) ∧
        RealCut O T A b f state i (own i) := Classical.choose_spec (each i) ai
    let M (x : P) := A x ∧ own (b x) x
    have join (x y : P) (hx : M x) (hy : M y) (lt : EarlierAt T (b x) (b y)) :
        O.le x y := by
      have i := rev.base _ hx.1
      have j := rev.base _ hy.1
      let ⟨R,_,rx,ry⟩ := all _ _ i j
      let ⟨z,rz,zx,xz⟩ := (atBlock _ i).2.transfer rx false hx.2 (T.refl _)
      let ⟨localY,cutY⟩ := atBlock _ j
      let ⟨v,hv,vy,zv⟩ := ry.transfer cutY true rz (lt.weakenLeft zx)
      have le := line.le (rev.left (localY.toA up hv) hy.1 vy)
      exact O.trans (O.trans xz zv) (localY.monotone line hv hy.2 le)
    refine ⟨M,fun _ h => (atBlock _ (rev.base _ h.1)).1.toV h.2,?_,?_⟩
    · intro x y hx hy
      by_cases xy : T.le (b x) (b y)
      · by_cases yx : T.le (b y) (b x)
        · have eq := T.antisymm xy yx
          let ⟨_,_,_,_,good⟩ := (atBlock _ (rev.base _ hy.1)).1
          have kx : own (b y) x := eq ▸ hx.2
          exact good.chain x y kx hy.2
        exact Or.inl (join x y hx hy yx)
      exact Or.inr (join y x hy hx xy)
    · intro y wy
      have ay := up.sub _ wy
      have j := rev.base _ ay
      have loc := (atBlock _ j).1
      let ⟨a,_,aj,_,good⟩ := loc
      cases good.covers y ⟨wy,T.trans aj (rev.lo _ ay)⟩ with
      | inl ky => exact Or.inl ⟨ay,ky⟩
      | inr miss =>
        let ⟨x,kx,xy,bad⟩ := miss
        have ax := loc.toA up kx
        by_cases back : T.le (b y) (b x)
        · have eq := T.antisymm back (rev.mono _ _ ax ay xy)
          exact Or.inr ⟨x,⟨ax,eq ▸ kx⟩,xy,bad⟩
        let ⟨v,av,hv,vy,xv⟩ := existingBefore line rev up all own atBlock j kx back
        have earlier := rev.left av ay vy
        exact Or.inr ⟨v,⟨av,hv⟩,line.le earlier,
          fun le => bad.1 (O.trans xv le),fun le => earlier (line.ext _ _ le)⟩
  exact Region.empty (fun x h => seed ⟨x,h⟩)

theorem Region.ofBoxes (line : ExtendsLine O T) (paint : Colors O f)
    (conv : ConvexIn T A) (boxes : ∀ x y, A x → A y → T.le x y →
      Region O T (Box T x y)) : Region O T A := by
  apply Region.fromStarts line
  intro y ay
  apply Region.fromTails line paint
  intro x hx
  apply Region.restrict (boxes _ _ hx.1 ay hx.2) line
  · exact fun _ h => ⟨h.2,h.1.2⟩
  · intro v w z hv hz vw wz
    exact ⟨⟨conv v w z hv.1.1 hz.1.1 vw wz,T.trans wz hz.1.2⟩,T.trans hv.2 vw⟩

end Fishbone

-- greedy/Fishbone/Separation.lean
/- Dense separation by intervals admitting no greedy selection.
   Work directly with points, never a quotient universe. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P : Type u} {O T : Poset P} {n : Nat} {f : P → Fin n}
  {x y z v : P} {A B : P → Prop}

def Gap (O T : Poset P) (x y : P) : Prop := T.le x y ∧ ¬ Region O T (Box T x y)
def Twin (O T : Poset P) (x y : P) : Prop := ¬ Gap O T x y ∧ ¬ Gap O T y x
def FieldIn (O T : Poset P) (x y z : P) : Prop := Gap O T x z ∧ Gap O T z y

theorem Gap.early (h : Gap O T x y) : EarlierAt T x y := by
  intro yx
  have eq := T.antisymm h.1 yx
  exact h.2 (eq ▸ Region.singleton O T _)

theorem Gap.never (O T : Poset P) (x : P) : ¬ Gap O T x x :=
  fun h => h.early (T.refl x)

theorem Gap.asym (h : Gap O T x y) : ¬ Gap O T y x := fun back => h.early back.1

theorem Gap.left (h : Gap O T x y) (line : ExtendsLine O T) (le : T.le z x) :
    Gap O T z y :=
  ⟨T.trans le h.1,fun good => h.2 (good.box line
    (fun _ box => ⟨T.trans le box.1,box.2⟩))⟩

theorem Gap.right (h : Gap O T x y) (line : ExtendsLine O T) (le : T.le y z) :
    Gap O T x z :=
  ⟨T.trans h.1 le,fun good => h.2 (good.box line
    (fun _ box => ⟨box.1,T.trans box.2 le⟩))⟩

theorem Gap.split (h : Gap O T x y) (line : ExtendsLine O T) (z : P) :
    Gap O T x z ∨ Gap O T z y := by
  apply Classical.byContradiction
  intro neither
  have xz := line.le (show EarlierAt T x z from fun zx => neither (Or.inr (h.left line zx)))
  have zy := line.le (show EarlierAt T z y from fun yz => neither (Or.inl (h.right line yz)))
  have first : Region O T (Box T x z) :=
    Classical.byContradiction (fun no => neither (Or.inl ⟨xz,no⟩))
  have second : Region O T (Box T z y) :=
    Classical.byContradiction (fun no => neither (Or.inr ⟨zy,no⟩))
  let D (v : P) := EarlierAt T z v ∧ T.le v y
  have part : Region O T D := second.restrict line
    (fun _ g => ⟨line.le g.1,g.2⟩)
    (fun _ _ _ a b ac cb => ⟨a.1.weakenRight ac,T.trans cb b.2⟩)
  apply h.2
  apply first.join part line
  · intro v
    constructor
    · intro g
      by_cases vz : T.le v z
      · exact Or.inl ⟨g.1,vz⟩
      exact Or.inr ⟨vz,g.2⟩
    · intro g
      exact Or.elim g (fun a => ⟨a.1,T.trans a.2 zy⟩)
        (fun a => ⟨T.trans xz (line.le a.1),a.2⟩)
  · exact fun _ _ a b => b.1.weakenLeft a.2

theorem Twin.refl (O T : Poset P) (x : P) : Twin O T x x :=
  ⟨Gap.never O T x,Gap.never O T x⟩

theorem Twin.symm (h : Twin O T x y) : Twin O T y x := ⟨h.2,h.1⟩

theorem Twin.trans (h : Twin O T x y) (line : ExtendsLine O T)
    (g : Twin O T y z) : Twin O T x z :=
  ⟨fun a => Or.elim (a.split line y) h.1 g.1,fun a => Or.elim (a.split line y) g.2 h.2⟩

theorem Twin.same (h : Twin O T x y) (line : ExtendsLine O T) :
    Twin O T x = Twin O T y :=
  funext (fun _ => propext ⟨fun g => h.symm.trans line g,fun g => h.trans line g⟩)

theorem twinCases (O T : Poset P) (x y : P) :
    Gap O T x y ∨ Gap O T y x ∨ Twin O T x y := by
  by_cases a : Gap O T x y
  · exact Or.inl a
  by_cases b : Gap O T y x
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr ⟨a,b⟩)

theorem twinConvex (line : ExtendsLine O T) (x : P) : ConvexIn T (Twin O T x) :=
  fun _ _ _ a b ac cb =>
    ⟨fun g => b.1 (g.right line cb),fun g => a.2 (g.left line ac)⟩

theorem twinRegion (line : ExtendsLine O T) (paint : Colors O f) (x : P) :
    Region O T (Twin O T x) := by
  apply Region.ofBoxes line paint (twinConvex line x)
  intro y z a b yz
  exact Classical.byContradiction (fun no => (a.symm.trans line b).1 ⟨yz,no⟩)

theorem ConvexIn.meet (a : ConvexIn T A) (b : ConvexIn T B) :
    ConvexIn T (fun v => A v ∧ B v) := fun x y z h k xy yz =>
  ⟨a x y z h.1 k.1 xy yz,b x y z h.2 k.2 xy yz⟩

theorem fieldConvex (line : ExtendsLine O T) (x y : P) :
    ConvexIn T (FieldIn O T x y) :=
  fun _ _ _ a b ac cb => ⟨a.1.right line ac,b.2.left line cb⟩

theorem Gap.congrRight (h : Gap O T x y) (line : ExtendsLine O T)
    (same : Twin O T y z) : Gap O T x z :=
  Or.elim (h.split line z) (fun a => a) (fun a => False.elim (same.2 a))

theorem Gap.congrLeft (h : Gap O T x y) (line : ExtendsLine O T)
    (same : Twin O T x z) : Gap O T z y :=
  Or.elim (h.split line z) (fun a => False.elim (same.1 a)) (fun a => a)

theorem FieldIn.congr (h : FieldIn O T x y z) (line : ExtendsLine O T)
    (same : Twin O T z v) : FieldIn O T x y v :=
  ⟨h.1.congrRight line same,h.2.congrLeft line same⟩

theorem Gap.dense (h : Gap O T x y) (line : ExtendsLine O T)
    (paint : Colors O f) : ∃ z, FieldIn O T x y z := by
  apply Classical.byContradiction
  intro none
  let D := Box T x y
  let slice (z t : P) := Twin O T z t ∧ D t
  have good (z : P) : Region O T (slice z) :=
    (twinRegion line paint z).restrict line (fun _ h => h.1)
      ((twinConvex line z).meet (boxConvex T x y))
  apply h.2
  apply (good x).join (good y) line
  · intro z
    constructor
    · intro hz
      by_cases xz : Gap O T x z
      · exact Or.inr ⟨⟨fun yz => yz.early hz.2,fun zy => none ⟨z,xz,zy⟩⟩,hz⟩
      exact Or.inl ⟨⟨xz,fun zx => zx.early hz.1⟩,hz⟩
    · exact fun g => Or.elim g And.right And.right
  · exact fun _ _ a b => ((h.congrLeft line a.1).congrRight line b.1).early

theorem Gap.notInside (h : Gap O T x y) (line : ExtendsLine O T)
    (paint : Colors O f) : ¬ Region O T (FieldIn O T x y) := by
  intro good
  let ⟨z,hz⟩ := h.dense line paint
  let ⟨v,hv⟩ := hz.2.dense line paint
  exact hv.1.2 (good.box line (fun _ box => ⟨hz.1.right line box.1,hv.2.left line box.2⟩))

end Fishbone

-- greedy/Fishbone/Uniform.lean
/- A homogeneous interval for every comparison type. The diagonal
   comparisons simultaneously force density of each present color. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P : Type u} {O T : Poset P} {n : Nat} {f : P → Fin n}
  {x y z v : P} {A B : P → Prop} {a b c : Fin n}

def PairHit (O : Poset P) (A : P → Prop) (f : P → Fin n) (a b : Fin n) : Prop :=
  ∃ x y, A x ∧ A y ∧ f x = a ∧ f y = b ∧ O.le x y

theorem PairHit.mono (p : PairHit O A f a b) (sub : ∀ t, A t → B t) : PairHit O B f a b := by
  let ⟨x,y,hx,hy,ax,by',xy⟩ := p
  exact ⟨x,y,sub _ hx,sub _ hy,ax,by',xy⟩

def Settled (O T : Poset P) (A : P → Prop) (f : P → Fin n) (a b : Fin n) : Prop :=
  PairHit O A f a b → ∀ x y, A x → A y → Gap O T x y →
    PairHit O (FieldIn O T x y) f a b

theorem Settled.restrict (p : Settled O T A f a b) (sub : ∀ t, B t → A t) :
    Settled O T B f a b := fun hit x y hx hy g =>
  p (hit.mono sub) x y (sub _ hx) (sub _ hy) g

theorem settleMany (line : ExtendsLine O T) (f : P → Fin n) (start : Gap O T x y)
    (cs : List (Fin n × Fin n)) :
    ∃ v w, Gap O T v w ∧ ∀ q, q ∈ cs → Settled O T (FieldIn O T v w) f q.1 q.2 := by
  induction cs with
  | nil => exact ⟨x,y,start,fun _ mem => by cases mem⟩
  | cons p cs ih =>
    let ⟨i,j,g,rest⟩ := ih
    let D := FieldIn O T i j
    have here : ∃ v w, Gap O T v w ∧ (∀ t, FieldIn O T v w t → D t) ∧
        Settled O T (FieldIn O T v w) f p.1 p.2 := by
      by_cases small : ∃ v w, D v ∧ D w ∧ Gap O T v w ∧
          ¬ PairHit O (FieldIn O T v w) f p.1 p.2
      · let ⟨v,w,hv,hw,vw,no⟩ := small
        exact ⟨v,w,vw,fun t h => fieldConvex line i j v t w hv hw h.1.1 h.2.1,
          fun hit => False.elim (no hit)⟩
      exact ⟨i,j,g,fun _ h => h,fun _ v w hv hw vw =>
        Classical.byContradiction (fun no => small ⟨v,w,hv,hw,vw,no⟩)⟩
    let ⟨v,w,vw,sub,yes⟩ := here
    refine ⟨v,w,vw,?_⟩
    intro q mem
    cases mem with
    | head => exact yes
    | tail _ h => exact (rest q h).restrict sub

theorem listedPairs (n : Nat) : HasListing (Fin n × Fin n) := by
  let ⟨xs,cover⟩ := finListing n
  have rows (cs : List (Fin n)) : ∃ out : List (Fin n × Fin n),
      ∀ a b, a ∈ cs → (a,b) ∈ out := by
    induction cs with
    | nil => exact ⟨[],fun _ _ h => by cases h⟩
    | cons i cs ih =>
      let ⟨out,rest⟩ := ih
      refine ⟨(xs.map (fun j => (i,j))) ++ out,?_⟩
      intro a b ha
      cases ha with
      | head => exact FiniteDomain.memLeft out (FiniteDomain.memMap (fun j => (i,j)) (cover b))
      | tail _ h => exact FiniteDomain.memRight _ (rest a b h)
  let ⟨out,all⟩ := rows xs
  exact ⟨out,fun q => all q.1 q.2 (cover _)⟩

structure UniformField (O T : Poset P) (A : P → Prop) (f : P → Fin n) : Prop where
  line : ExtendsLine O T
  paint : Colors O f
  field : ∃ i j, Gap O T i j ∧ A = FieldIn O T i j
  settled : ∀ a b, Settled O T A f a b

theorem uniformField (line : ExtendsLine O T) (paint : Colors O f) (start : Gap O T x y) :
    ∃ D, UniformField O T D f := by
  let ⟨cs,cover⟩ := listedPairs n
  let ⟨i,j,g,all⟩ := settleMany line f start cs
  exact ⟨FieldIn O T i j,line,paint,⟨i,j,g,rfl⟩,fun a b => all (a,b) (cover _)⟩

theorem UniformField.conv (h : UniformField O T A f) : ConvexIn T A := by
  let ⟨i,j,_,eq⟩ := h.field
  exact eq.symm ▸ fieldConvex h.line i j

theorem UniformField.fill (h : UniformField O T A f) (az : A z)
    (ax : A x) (ay : A y) (g : Gap O T x y) :
    ∃ w, A w ∧ Gap O T x w ∧ Gap O T w y ∧ f w = f z := by
  let ⟨w,_,hw,_,wz,_⟩ :=
    h.settled (f z) (f z) ⟨z,z,az,az,rfl,rfl,O.refl _⟩ x y ax ay g
  exact ⟨w,h.conv _ _ _ ax ay hw.1.1 hw.2.1,hw.1,hw.2,wz⟩

theorem UniformField.step (h : UniformField O T A f)
    (same : f x = f y) (g : Gap O T x y) : O.le x y := by
  cases h.paint x y same with
  | inl xy => exact xy
  | inr yx => exact False.elim (g.early (h.line.ext _ _ yx))

theorem UniformField.arrow (h : UniformField O T A f) (ax : A x) (ay : A y)
    (hit : PairHit O A f (f x) (f y)) (g : Gap O T x y) : O.le x y := by
  let ⟨u,w,hu,hw,ux,wy,uw⟩ := h.settled _ _ hit x y ax ay g
  exact O.trans (h.step ux.symm hu.1) (O.trans uw (h.step wy hw.2))

theorem UniformField.three (h : UniformField O T A f) :
    ∃ r s t, A r ∧ A s ∧ A t ∧ Gap O T r s ∧ Gap O T s t := by
  let ⟨i,j,g,eq⟩ := h.field
  let ⟨s,hs⟩ := g.dense h.line h.paint
  let ⟨r,hr⟩ := hs.1.dense h.line h.paint
  let ⟨t,ht⟩ := hs.2.dense h.line h.paint
  rw [eq]
  exact ⟨r,s,t,⟨hr.1,hs.2.left h.line hr.2.1⟩,hs,
    ⟨hs.1.right h.line ht.1.1,ht.2⟩,hr.2,ht.1⟩

theorem UniformField.compose (h : UniformField O T A f)
    (ab : PairHit O A f a b) (bc : PairHit O A f b c) : PairHit O A f a c := by
  let ⟨r,s,t,ar',as',at',rs,st⟩ := h.three
  let ⟨p,q,hp,hq,pa,qb,pq⟩ := h.settled _ _ ab r s ar' as' rs
  let ⟨d,e,hd,he,db,ec,de⟩ := h.settled _ _ bc s t as' at' st
  have qd := h.step (qb.trans db.symm) (hq.2.right h.line hd.1.1)
  exact ⟨p,e,h.conv _ _ _ ar' as' hp.1.1 hp.2.1,h.conv _ _ _ as' at' he.1.1 he.2.1,
    pa,ec,O.trans pq (O.trans qd de)⟩

/-- Ascend the finite preorder. Only color comparisons witnessed
    inside the chosen field are eligible, including comparisons inside
    one block. This makes maximal colors upward closed pointwise. -/
theorem UniformField.maximal (h : UniformField O T A f) (ax : A x) :
    ∃ m, A m ∧ PairHit O A f (f x) (f m) ∧ ∀ z, A z →
      PairHit O A f (f m) (f z) → PairHit O A f (f z) (f m) := by
  have aux (cs : List (Fin n)) :
      ∃ m, A m ∧ PairHit O A f (f x) (f m) ∧ ∀ z, A z → f z ∈ cs →
        PairHit O A f (f m) (f z) → PairHit O A f (f z) (f m) := by
    induction cs with
    | nil => exact ⟨x,ax,⟨x,x,ax,ax,rfl,rfl,O.refl _⟩,fun _ _ mem => by cases mem⟩
    | cons i cs ih =>
      let ⟨m,am,xm,rest⟩ := ih
      by_cases next : ∃ y, A y ∧ f y = i ∧ PairHit O A f (f m) (f y)
      · let ⟨y,ay,yi,my⟩ := next
        refine ⟨y,ay,h.compose xm my,?_⟩
        intro z az mem yz
        cases mem with
        | head => exact ⟨y,y,ay,ay,yi,rfl,O.refl _⟩
        | tail _ old => exact h.compose (rest _ az old (h.compose my yz)) my
      · refine ⟨m,am,xm,?_⟩
        intro z az mem mz
        cases mem with
        | head => exact False.elim (next ⟨z,az,rfl,mz⟩)
        | tail _ old => exact rest _ az old mz
  let ⟨cs,cover⟩ := finListing n
  let ⟨m,am,xm,all⟩ := aux cs
  exact ⟨m,am,xm,fun z az => all z az (cover _)⟩

end Fishbone

-- greedy/Fishbone/DenseGreedy.lean
/- Complete the dense step by gluing choices over twin classes.
   The first occupied block, if present, is treated separately. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P : Type u} {O T : Poset P} {n : Nat} {f : P → Fin n}
  {A W V K : P → Prop} {x y z : P}

/-- A blockwise up-set already comparable in the correct direction
    across different blocks has a greedy choice. The local choice
    depends on the block predicate, not an arbitrary representative. -/
theorem UniformField.cells (h : UniformField O T A f)
    (sub : ∀ x, V x → A x)
    (up : ∀ x y, V x → A y → O.le x y → Twin O T x y → V y)
    (cross : ∀ x y, V x → V y → Gap O T x y → O.le x y) :
    ∃ K, Chosen O T V K := by
  let piece (D : P → Prop) (x : P) := V x ∧ D x
  have each (D : P → Prop) : ∃ R,
      (∃ a, D = Twin O T a) → Chosen O T (piece D) R := by
    by_cases cell : ∃ a, D = Twin O T a
    · let ⟨a,eq⟩ := cell
      rw [eq]
      have good : Region O T (fun z => A z ∧ Twin O T a z) :=
        (twinRegion h.line h.paint a).restrict h.line (fun _ p => p.2)
          (h.conv.meet (twinConvex h.line a))
      have rising : UpIn O (fun z => A z ∧ Twin O T a z) (piece (Twin O T a)) :=
        ⟨fun _ p => ⟨sub _ p.1,p.2⟩,fun x y hx hy xy =>
          ⟨up _ _ hx.1 hy.1 xy (hx.2.symm.trans h.line hy.2),hy.2⟩⟩
      let ⟨R,ok⟩ := good _ rising
      exact ⟨R,fun _ => ok⟩
    exact ⟨V,fun bad => False.elim (cell bad)⟩
  let role (D : P → Prop) := Classical.choose (each D)
  have valid (a : P) : Chosen O T (piece (Twin O T a)) (role (Twin O T a)) :=
    Classical.choose_spec (each _) ⟨a,rfl⟩
  let M (x : P) := role (Twin O T x) x
  have includeM (a x : P) (rx : role (Twin O T a) x) : M x := by
    have eq := ((valid a).sub _ rx).2.same h.line
    show role (Twin O T x) x
    exact eq ▸ rx
  have below (z : P) (mz : M z) := ((valid z).sub _ mz).1
  refine ⟨M,below,?_,?_⟩
  · intro x y mx my
    cases twinCases O T x y with
    | inl gap => exact Or.inl (cross x y (below _ mx) (below _ my) gap)
    | inr rest =>
      cases rest with
      | inl gap => exact Or.inr (cross y x (below _ my) (below _ mx) gap)
      | inr same =>
        have rx : role (Twin O T y) x := same.same h.line ▸ mx
        exact (valid y).chain _ _ rx my
  · intro y vy
    exact ((valid y).covers _ ⟨vy,Twin.refl O T y⟩).mono (includeM y)

def Beyond (O T : Poset P) (W : P → Prop) (x : P) :=
  ∃ y, W y ∧ Gap O T y x

def FirstPart (O T : Poset P) (W : P → Prop) (x : P) :=
  W x ∧ ¬ Beyond O T W x

theorem Beyond.up (h : Beyond O T W x) (line : ExtendsLine O T) (le : T.le x y) :
    Beyond O T W y := by
  let ⟨z,wz,zx⟩ := h
  exact ⟨z,wz,zx.right line le⟩

theorem UniformField.firstPart (h : UniformField O T A f) (up : UpIn O A W) :
    ∃ K, Chosen O T (FirstPart O T W) K := by
  apply h.cells (fun _ p => up.sub _ p.1)
  · intro x y hx ay xy same
    refine ⟨up.up x y hx.1 ay xy,?_⟩
    intro after
    let ⟨z,wz,zy⟩ := after
    exact hx.2 ⟨z,wz,zy.congrRight h.line same.symm⟩
  · intro x y hx hy gap
    exact False.elim (hy.2 ⟨x,hx.1,gap⟩)

theorem UniformField.anchor (h : UniformField O T A f)
    (up : UpIn O A W) (seed : ∃ x, W x) (chosen : Chosen O T (FirstPart O T W) K) :
    ∃ b, A b ∧ ∀ z, A z → Beyond O T W z → PairHit O A f (f b) (f z) →
       W z ∧ Upper O K z := by
  by_cases occupied : ∃ x, K x
  · let ⟨i,cof⟩ := cofinalClass chosen.chain occupied (finListing n) (fun x c => f x = c)
      (fun x _ => ⟨f x,rfl⟩)
    let ⟨a,ha⟩ := occupied
    let ⟨b,kb,_,bi⟩ := cof _ ha
    refine ⟨b,up.sub _ (chosen.sub _ kb).1,?_⟩
    intro z az after bz
    let ⟨t,wt,tz⟩ := after
    have upper : Upper O K z := by
      intro x kx
      let ⟨y,ky,xy,yi⟩ := cof _ kx
      have first := chosen.sub _ ky
      have yz := Or.elim (tz.split h.line y)
        (fun ty => False.elim (first.2 ⟨t,wt,ty⟩)) (fun g => g)
      have fy : PairHit O A f (f y) (f z) := (bi.trans yi.symm) ▸ bz
      exact O.trans xy (h.arrow (up.sub _ first.1) az fy yz)
    exact ⟨up.up _ _ (chosen.sub _ kb).1 az (upper _ kb),upper⟩
  · have chain : IsChain T.dual W := fun x y _ _ => h.line.total y x
    let ⟨i,coi⟩ := cofinalClass chain seed (finListing n) (fun x c => f x = c)
      (fun x _ => ⟨f x,rfl⟩)
    let ⟨a,wa⟩ := seed
    let ⟨b,wb,_,bi⟩ := coi _ wa
    refine ⟨b,up.sub _ wb,?_⟩
    intro z az after bz
    let ⟨t,wt,tz⟩ := after
    let ⟨y,wy,yt,yi⟩ := coi _ wt
    have fy : PairHit O A f (f y) (f z) := (bi.trans yi.symm) ▸ bz
    exact ⟨up.up _ _ wy az (h.arrow (up.sub _ wy) az fy (tz.left h.line yt)),
      fun x kx => False.elim (occupied ⟨x,kx⟩)⟩

theorem UniformField.good (h : UniformField O T A f) : Region O T A := by
  intro W up
  let ⟨K,chosen⟩ := h.firstPart up
  by_cases seed : ∃ x, W x
  · let ⟨b,ab,anchor⟩ := h.anchor up seed chosen
    let ⟨m,am,bm,maximal⟩ := h.maximal ab
    let D (x : P) := A x ∧ Beyond O T W x ∧ PairHit O A f (f m) (f x)
    have valid (x : P) (dx : D x) : W x ∧ Upper O K x :=
      anchor _ dx.1 dx.2.1 (h.compose bm dx.2.2)
    have rise (x y : P) (dx : D x) (ay : A y) (xy : O.le x y) : D y :=
      ⟨ay,dx.2.1.up h.line (h.line.ext _ _ xy),
        h.compose dx.2.2 ⟨x,y,dx.1,ay,rfl,rfl,xy⟩⟩
    have cross (x y : P) (dx : D x) (dy : D y) (g : Gap O T x y) : O.le x y :=
      h.arrow dx.1 dy.1 (h.compose (maximal _ dx.1 dx.2.2) dy.2.2) g
    let ⟨R,ok⟩ := h.cells (V := D) (fun _ hy => hy.1)
      (fun x y hx ay le _ => rise x y hx ay le) cross
    let M (x : P) := K x ∨ R x
    have later (x : P) (rx : R x) := valid x (ok.sub x rx)
    refine ⟨M,fun x hx => Or.elim hx (fun kx => (chosen.sub x kx).1)
      (fun rx => (later _ rx).1),
      joinChosen chosen.chain ok.chain (fun _ hx => (later _ hx).2) (fun _ => Iff.rfl),?_⟩
    intro y wy
    by_cases after : Beyond O T W y
    · by_cases dy : D y
      · exact (ok.covers _ dy).mono (fun _ hx => Or.inr hx)
      have ay := up.sub _ wy
      let ⟨x,wx,xy⟩ := after
      let ⟨v,av,xv,vy,vm⟩ := h.fill am (up.sub _ wx) ay xy
      have dv : D v := ⟨av,⟨x,wx,xv⟩,m,m,am,am,rfl,vm.symm,O.refl _⟩
      have pred : ∃ z, R z ∧ T.le z v := by
        cases ok.covers _ dv with
        | inl rv => exact ⟨v,rv,T.refl _⟩
        | inr miss =>
          let ⟨z,rz,zv,_⟩ := miss
          exact ⟨z,rz,zv⟩
      let ⟨z,rz,zv⟩ := pred
      have zy := vy.left h.line zv
      exact Or.inr ⟨z,Or.inr rz,zy.1,fun le => dy (rise _ _ (ok.sub _ rz) ay le),
        fun le => zy.early (h.line.ext _ _ le)⟩
    exact (chosen.covers _ ⟨wy,after⟩).mono (fun _ hx => Or.inl hx)
  exact ⟨W,fun _ h => h,fun x _ wx => False.elim (seed ⟨x,wx⟩),fun _ wy => Or.inl wy⟩

theorem allRegions (line : ExtendsLine O T) (paint : Colors O f) :
    Region O T (fun _ => True) := by
  apply Region.ofBoxes line paint (fun _ _ _ _ _ _ _ => trivial)
  intro x y _ _ xy
  apply Classical.byContradiction
  intro failed
  let ⟨D,h⟩ := uniformField line paint (show Gap O T x y from ⟨xy,failed⟩)
  let ⟨i,j,g,eq⟩ := h.field
  have good := h.good
  rw [eq] at good
  exact g.notInside line paint good

theorem leftGreedy (n : Nat) : GreedyAt.{u} n := by
  intro Q R T width ext total
  let ⟨f,paint⟩ := width.colors
  let ⟨K,ok⟩ := allRegions (T := T) ⟨ext,total⟩ paint (fun _ => True)
    ⟨fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩
  exact ⟨K,ok.chain,fun y no => Or.elim (ok.covers y trivial)
    (fun ky => False.elim (no ky)) (fun witness => witness)⟩

theorem countableSpine (width : WidthLE O n) (fit : Fits P Nat) : HasSpine O :=
  countableFromGreedy width fit (leftGreedy n)

theorem remainingInner {L : Type v} (inf : Fits Nat L) (width : WidthLE O n)
    (fit : Fits P L) (inner : InnerAt.{u,v} L n) : ∃ r, Represents O r :=
  structuralReduction inf width fit ((leftGreedy n).selection inf) inner

end Fishbone

-- regular/Fishbone/CardinalInduction.lean
/- Cardinal induction via initial segments. No cardinal library
   or supplied induction principle is needed. -/
set_option autoImplicit false
namespace Fishbone
universe u v w t
variable {P : Type u} {L : Type v} {I : Type w} {C : Type t}

theorem Fits.refl (P : Type u) : Fits P P := ⟨fun x => x, fun _ _ eq => eq⟩

def Smaller (S : Type u) (D : Type v) := Fits S D ∧ ¬ Fits D S

theorem Smaller.ofNot (lt : ¬ Fits L P) : Smaller P L :=
  ⟨Or.elim (Fits.total P L) (fun a => a) (fun a => False.elim (lt a)),lt⟩

/-- If a counterexample exists, choose one inside the first initial
    segment large enough to support it. A smaller counterexample
    would fit strictly below a point in that segment. -/
theorem cardinalInduction (goal : Type u → Prop)
    (step : ∀ D, (∀ S, Smaller S D → goal S) → goal D) (D : Type u) : goal D := by
  let ⟨R,rank⟩ := existsRanks D
  let pre (x : D) := {y : D // R y x}
  let fails (U : Type u) := ∃ S : Type u, Fits S U ∧ ¬ goal S
  have proper (U : Type u) (r : U → U → Prop) (good : Ranks r)
      (none : ∀ x, ¬ fails {y : U // r y x}) : ¬ fails U := by
    intro h
    let ⟨S,fit,no⟩ := h
    apply no
    apply step
    intro T lt
    cases fitsOrPredecessor good T with
    | inl big => exact False.elim (lt.2 (fit.trans big))
    | inr small =>
      let ⟨x,tx⟩ := small
      exact Classical.byContradiction (fun bad => none x ⟨T,tx,bad⟩)
  apply Classical.byContradiction
  intro no
  have first : ∃ x, fails (pre x) := by
    apply Classical.byContradiction
    intro missing
    exact proper D R rank (fun x h => missing ⟨x,h⟩) ⟨D,Fits.refl D,no⟩
  let ⟨x,hx,least⟩ := firstWitness rank.1 _ first
  apply proper (pre x) _ (rank.restrict (fun y => R y x)) _ hx
  intro y h
  let ⟨S,fit,bad⟩ := h
  apply least y.val y.property
  refine ⟨S,fit.trans ?_,bad⟩
  exact ⟨fun z => ⟨z.val.val,z.property⟩,
    fun _ _ eq => by
      have both := congrArg Subtype.val eq
      exact subEq (subEq both)⟩

/-- A union of at most C sets of size at most C fits C when C is
    infinite. Overlapping sets are allowed. -/
theorem unionBound (inf : Fits Nat C) (fit : Fits I C)
    (sets : I → P → Prop) (bounded : ∀ i, Fits (Subtype (sets i)) C) :
    Fits {x : P // ∃ i, sets i x} C := by
  let ⟨index,inj⟩ := fit
  let encode (i : I) := Classical.choose (bounded i)
  have sep (i : I) : Separates (encode i) := Classical.choose_spec (bounded i)
  let D := {x : P // ∃ i, sets i x}
  let which (x : D) := Classical.choose x.property
  let make (x : D) : Subtype (sets (which x)) := ⟨x.val,Classical.choose_spec x.property⟩
  let code (x : D) := encode (which x) (make x)
  have same (x y : D) (i : I) (a : which x = i) (b : which y = i)
      (eq : code x = code y) : x = y := by
    let xx : Subtype (sets i) := ⟨x.val,a ▸ (make x).property⟩
    let yy : Subtype (sets i) := ⟨y.val,b ▸ (make y).property⟩
    have move (z : D) (p : which z = i) :
        code z = encode i ⟨z.val,p ▸ (make z).property⟩ := by
      cases p
      rfl
    have atI : encode i xx = encode i yy :=
      (move x a).symm.trans (eq.trans (move y b))
    have vals := congrArg Subtype.val (sep i _ _ atI)
    exact subEq vals
  apply Fits.trans _ (infiniteSquare inf)
  refine ⟨fun x => (index (which x),code x),?_⟩
  intro x y eq
  let ⟨top,second⟩ := Prod.mk.inj eq
  exact same _ _ _ (inj _ _ top) rfl second

/-- Cardinal regularity as the small-union property. -/
def RegularSize (L : Type u) : Prop :=
  ∀ I P : Type u, ¬ Fits L I → ∀ sets : I → P → Prop,
    (∀ i, ¬ Wide L (sets i)) → ¬ Wide L (fun x => ∃ i, sets i x)

/-- A predecessor scale witnesses regularity of a successor.
    By permitting C in another universe this includes aleph-one. -/
theorem regularSuccessor (inf : Fits Nat C) (lt : ¬ Fits P C)
    (bound : ∀ I : Type u, ¬ Fits P I → Fits I C) : RegularSize P := by
  intro I Q small sets each big
  apply lt
  apply Fits.trans (Wide.iffFits.mp big)
  exact unionBound inf (bound I small) sets
    (fun i => bound _ (fun fits => each i (Wide.iffFits.mpr fits)))

end Fishbone

-- regular/Fishbone/Regular.lean
/- Components at regular uncountable scales.
   Incomparability paths give a shorter route than wing recursion. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P L : Type u} {C : Type v} {O : Poset P} {x y : P} {n : Nat}

def Walk (O : Poset P) : Nat → P → P → Prop
  | 0, x, y => x = y
  | Nat.succ j, x, y => ∃ z : Subtype (Incomp O x), Walk O j z.val y

def Reach (O : Poset P) (x y : P) : Prop := ∃ j, Walk O j x y

theorem Reach.refl (O : Poset P) (x : P) : Reach O x x := ⟨0,rfl⟩

theorem Reach.prepend {z : P} (edge : Incomp O x y) (path : Reach O y z) :
    Reach O x z := by
  let ⟨j,h⟩ := path
  exact ⟨j+1,⟨y,edge⟩,h⟩

theorem Reach.apart (O : Poset P) (x y : P) (apart : Reach O x ≠ Reach O y) :
    O.le x y ∨ O.le y x := by
  apply Classical.byContradiction
  intro no
  have edge : Incomp O x y := ⟨fun h => no (Or.inl h),fun h => no (Or.inr h)⟩
  apply apart
  apply funext
  intro z
  exact propext ⟨Reach.prepend ⟨edge.2,edge.1⟩,Reach.prepend edge⟩

theorem smallSingleton (inf : Fits Nat L) (x : P) : ¬ Wide L (fun y => x = y) := by
  intro wide
  let ⟨g,sep,all⟩ := wide
  let ⟨j,inj⟩ := inf
  have eq := (all (j 0)).symm.trans (all (j 1))
  exact Nat.noConfusion (inj _ _ (sep _ _ eq))

theorem smallWalk (inf : Fits Nat L) (regular : RegularSize L)
    (neighbors : ∀ x, ¬ Wide L (Incomp O x)) (k : Nat) (x : P) :
    ¬ Wide L (Walk O k x) := by
  induction k generalizing x with
  | zero => exact smallSingleton inf x
  | succ r ih =>
    exact regular (Subtype (Incomp O x)) P
      (fun fit => neighbors x (Wide.iffFits.mpr fit))
      (fun z => Walk O r z.val) (fun z => ih z.val)

theorem smallReach (inf : Fits Nat L) (unc : ¬ Fits L Nat)
    (regular : RegularSize L) (neighbors : ∀ x, ¬ Wide L (Incomp O x))
    (x : P) : ¬ Wide L (Reach O x) := by
  let J := ULift.{u} Nat
  have smallJ : ¬ Fits L J := fun fits => unc (fits.trans
    ⟨ULift.down,fun a b eq => by cases a; cases b; exact congrArg ULift.up eq⟩)
  have small := regular J P smallJ (fun k => Walk O k.down x)
    (fun k => smallWalk inf regular neighbors k.down x)
  intro big
  apply small
  apply big.mono
  intro y h
  let ⟨j,path⟩ := h
  exact ⟨ULift.up j,path⟩

theorem smallComponent (inf : Fits Nat L) (small : ∀ x, ¬ Wide L (Reach O x))
    (i : P → Prop) : ¬ Wide L (fun x => Reach O x = i) := by
  intro many
  let ⟨x,hx⟩ := many.inhabited inf
  apply small x
  apply many.mono
  intro y hy
  have eq : Reach O x = Reach O y := hx.trans hy.symm
  exact Eq.mpr (congrFun eq y) (Reach.refl O y)

def SolvedWidth (n : Nat) (L : Type u) : Prop :=
  ∀ (Q : Type u) (R : Poset Q), WidthLE R n → Fits Q L → ∃ r, Represents R r

def BelowSolved (n : Nat) (L : Type u) : Prop :=
  ∀ S : Type u, Smaller S L → SolvedWidth n S

theorem gluedSmallComponents (width : WidthLE O n) (small : ∀ x, ¬ Wide L (Reach O x))
    (inf : Fits Nat L) (smaller : BelowSolved n L) : ∃ r, Represents O r := by
  let tag := Reach O
  have each (i : P → Prop) : ∃ r, Represents (O.induced (fun x => tag x = i)) r := by
    let D := {x : P // tag x = i}
    have lt : ¬ Fits L D := fun fit => smallComponent inf small i
      (Wide.iffFits.mpr fit)
    exact smaller D (Smaller.ofNot lt) D _ (width.induced _) (Fits.refl D)
  let ⟨s,rep,_⟩ := glueSeparated O tag (Reach.apart O)
    (fun i => Classical.choose (each i)) (fun i => Classical.choose_spec (each i))
  exact ⟨s,rep⟩

theorem regularInner (inf : Fits Nat L) (unc : ¬ Fits L Nat)
    (regular : RegularSize L) (smaller : BelowSolved n L) :
    InnerAt.{u,u} L n := by
  intro Q R width _ inner
  exact gluedSmallComponents width (smallReach inf unc regular inner.neighbors) inf smaller

theorem regularStep (inf : Fits Nat L) (unc : ¬ Fits L Nat)
    (regular : RegularSize L) (smaller : BelowSolved n L) : SolvedWidth n L :=
  fun _ _ width fit => remainingInner inf width fit (regularInner inf unc regular smaller)

theorem countableWidth (n : Nat) (small : Fits L Nat) : SolvedWidth n L :=
  fun _ _ width fit => (representatives_iff_spine _).mpr (countableSpine width (fit.trans small))

theorem firstUncountable (n : Nat) (unc : ¬ Fits L Nat)
    (bound : ∀ I : Type u, ¬ Fits L I → Fits I Nat) : SolvedWidth n L :=
  regularStep (Smaller.ofNot unc).1 unc (regularSuccessor (Fits.refl Nat) unc bound)
    (fun S lt => countableWidth n (bound S lt.2))

/-- The sole remaining case. The smaller-cardinal hypothesis is now
    justified by a proved induction principle, not a recursive axiom. -/
def SingularStep (n : Nat) : Prop :=
  ∀ L : Type u, Fits Nat L → ¬ Fits L Nat → ¬ RegularSize L →
    BelowSolved n L → InnerAt.{u,u} L n

theorem onlySingular (n : Nat) (step : SingularStep.{u} n) (L : Type u) :
    SolvedWidth n L := by
  apply cardinalInduction (SolvedWidth n) _ L
  intro D smaller
  by_cases small : Fits D Nat
  · exact countableWidth n small
  have inf := (Smaller.ofNot small).1
  by_cases regular : RegularSize D
  · exact regularStep inf small regular smaller
  exact fun _ _ width fit =>
    remainingInner inf width fit (step D inf small regular smaller)

theorem singularReduction (width : WidthLE O n) (step : SingularStep.{u} n) :
    HasSpine O :=
  (representatives_iff_spine _).mp (onlySingular n step P P O width (Fits.refl P))

theorem nextWidth (solved : SolvedWidth n P) (less : ¬ Fits L P)
    (inf : Fits Nat P) (bound : ∀ I : Type u, ¬ Fits L I → Fits I P) :
    SolvedWidth n L := by
  have big : ¬ Fits L Nat := fun lt => less (lt.trans inf)
  apply regularStep (Smaller.ofNot big).1 big (regularSuccessor inf less bound)
  exact fun S lt Q R w fit => solved Q R w (fit.trans (bound S lt.2))


def InitialRegular (L : Type u) : Prop :=
  ∀ S : Type u, Fits S L → ¬ Fits S Nat → RegularSize S

theorem regularPrefix (n : Nat) (all : InitialRegular L) : SolvedWidth n L := by
  let goal (S : Type u) := Fits S L → SolvedWidth n S
  have step (S : Type u) (ih : ∀ A : Type u, Smaller A S → goal A) :
      goal S := by
    intro fit
    by_cases small : Fits S Nat
    · exact countableWidth n small
    apply regularStep (Smaller.ofNot small).1 small (all S fit small)
    exact fun D lt => ih D lt (lt.1.trans fit)
  exact cardinalInduction goal step L (Fits.refl L)

theorem spineAtRegularPrefix (width : WidthLE O n)
    (ok : ∀ S : Type u, Fits S P → ¬ Fits S Nat → RegularSize S) : HasSpine O :=
  (representatives_iff_spine O).mp (regularPrefix n ok P O width (Fits.refl P))

/-- Thus at the singular scale we may insist also on a full-sized
    incomparability component. -/
theorem largeComponentReduction (width : WidthLE O n)
    (step : ∀ S : Type u, Fits Nat S → ¬ Fits S Nat → ¬ RegularSize S →
      BelowSolved n S → ∀ (Q : Type u) (R : Poset Q), WidthLE R n → Fits Q S →
        SmallInner S R → (∃ x, Wide S (Reach R x)) → ∃ r, Represents R r) :
    HasSpine O := by
  apply singularReduction width
  intro S inf unc sing smaller Q R w fit inner
  by_cases large : ∃ x, Wide S (Reach R x)
  · exact step S inf unc sing smaller Q R w fit inner large
  exact gluedSmallComponents w (fun x big => large ⟨x,big⟩) inf smaller

end Fishbone

-- schedule/Fishbone/Ladder.lean
/- Infinite scales in the ambient universe, using initial segments of
   a well-order on a power set. The order is comparison by injections. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {P : Type u} {I : Type u} {Q : Type v} {L : Type w}

theorem Fits.subset {A B : P → Prop} (sub : ∀ x, A x → B x) :
    Fits (Subtype A) (Subtype B) :=
  ⟨fun x => ⟨x.val,sub _ x.property⟩,fun _ _ eq => by
    have h := congrArg Subtype.val eq
    exact subEq h⟩

theorem Fits.power (P : Type u) : ¬ Fits (P → Prop) P := by
  intro hit
  let ⟨f,inj⟩ := hit
  let D (z : P) := ∃ S, f S = z ∧ ¬ S z
  have no : ¬ D (f D) := by
    intro h
    let ⟨S,eq,missing⟩ := h
    have same := inj _ _ eq
    exact missing (Eq.mpr (congrFun same _) h)
  exact no ⟨D,rfl,no⟩

theorem Smaller.first (h : Smaller P Q) (lt : Fits L P) : Smaller L Q :=
  ⟨lt.trans h.1,fun back => h.2 (back.trans lt)⟩

theorem Smaller.last (h : Smaller P Q) (lt : Fits Q L) : Smaller P L :=
  ⟨h.1.trans lt,fun back => h.2 (lt.trans back)⟩

/-- A family of representatives of infinite cardinalities, well-ordered
    by strict size. Each smaller infinite size has a representative.
    Preceding levels are themselves at most the size of the level. -/
structure Ladder (I : Type u) where
  size : I → Type u
  infinite : ∀ i, Fits Nat (size i)
  ranks : Ranks (fun i j => ¬ Fits (size j) (size i))
  find : ∀ i (S : Type u), Fits Nat S → ¬ Fits (size i) S →
    ∃ j, Fits S (size j) ∧ Fits (size j) S
  index : ∀ i, Fits {j // ¬ Fits (size i) (size j)} (size i)

def Prefix (R : P → P → Prop) (x : P) := {y // R y x}

def InitialSize (R : P → P → Prop) (x : P) :=
  Fits Nat (Prefix R x) ∧ ∀ z, R z x → ¬ Fits (Prefix R x) (Prefix R z)

theorem Ranks.minSize {R : P → P → Prop} (rank : Ranks R)
    (inf : Fits Nat Q) (big : ¬ Fits P Q) :
    ∃ x, InitialSize R x ∧ Fits Q (Prefix R x) ∧ Fits (Prefix R x) Q := by
  have some : ∃ x, Fits Q (Prefix R x) :=
    Or.elim (fitsOrPredecessor rank Q) (fun ok => False.elim (big ok)) (fun h => h)
  let ⟨x,fit,first⟩ := firstWitness rank.1 _ some
  refine ⟨x,⟨inf.trans fit,fun z zx back => first _ zx (fit.trans back)⟩,fit,?_⟩
  cases fitsOrPredecessor (rank.restrict (fun y => R y x)) Q with
  | inl fits => exact fits
  | inr existsY =>
    let ⟨y,f⟩ := existsY
    apply False.elim
    apply first y.val y.property
    apply Fits.trans f
    exact ⟨fun z => ⟨z.val.val,z.property⟩,fun _ _ eq => by
      have same := congrArg Subtype.val eq
      exact subEq (subEq same)⟩

theorem Ranks.ladder {R : P → P → Prop} (rank : Ranks R) :
    ∃ G : Ladder (Subtype (InitialSize R)), ∀ i, G.size i = Prefix R i.val := by
  let J := Subtype (InitialSize R)
  let size (i : J) := Prefix R i.val
  let smaller (i j : J) := ¬ Fits (size j) (size i)
  have iffR (i j : J) : smaller i j ↔ R i.val j.val := by
    refine ⟨?_,fun h => j.property.2 _ h⟩
    intro less
    by_cases eq : i.val = j.val
    · have same : i = j := subEq eq
      exact False.elim (less (same ▸ Fits.refl _))
    cases rank.2 _ _ eq with
    | inl h => exact h
    | inr h => exact False.elim (less (Fits.subset
        (A := fun z => R z j.val) (B := fun z => R z i.val) (fun _ lt => rank.trans lt h)))
  have ranked : Ranks smaller := by
    have eq : smaller = InvImage R (fun i : J => i.val) :=
      funext (fun i => funext (fun j => propext (iffR i j)))
    rw [eq]
    exact rank.restrict _
  have find (i : J) (S : Type u) (inf : Fits Nat S) (small : ¬ Fits (size i) S) :
      ∃ j, Fits S (size j) ∧ Fits (size j) S := by
    have bad : ¬ Fits P S := fun f => small (Fits.trans
      ((Fits.refl P).restrict (fun z => R z i.val)) f)
    let ⟨x,hx,lo,hi⟩ := rank.minSize inf bad
    exact ⟨⟨x,hx⟩,lo,hi⟩
  have cap (i : J) : Fits {j // smaller j i} (size i) := by
    refine ⟨fun j => ⟨j.val.val,(iffR _ _).mp j.property⟩,?_⟩
    intro a b same
    have values := congrArg Subtype.val same
    exact subEq (subEq values)
  exact ⟨⟨size,fun i => i.property.1,ranked,find,cap⟩,fun _ => rfl⟩

theorem scalesExist (inf : Fits Nat P) :
    ∃ (J : Type u) (G : Ladder J) (k : J), Fits P (G.size k) ∧ Fits (G.size k) P := by
  let ⟨R,rank⟩ := existsRanks (P → Prop)
  let ⟨x,hx,lo,hi⟩ := rank.minSize inf (Fits.power P)
  let ⟨G,desc⟩ := rank.ladder
  refine ⟨_,G,⟨x,hx⟩,?_⟩
  rw [desc]
  exact ⟨lo,hi⟩

variable (G : Ladder I) {i j k r : I}
def Ladder.lt (i j : I) : Prop := ¬ Fits (G.size j) (G.size i)
def Ladder.le (i j : I) : Prop := Fits (G.size i) (G.size j)

theorem Ladder.refl (x : I) : G.le x x := Fits.refl _

theorem Ladder.weak (h : G.lt i j) : G.le i j :=
  (Smaller.ofNot h).1

theorem Ladder.notLess (h : ¬ G.lt i j) : G.le j i :=
  Classical.byContradiction h

theorem Ladder.antisym (a : G.le i j) (b : G.le j i) : i = j :=
  Classical.byContradiction (fun ne => Or.elim (G.ranks.2 _ _ ne)
    (fun ij => ij b) (fun ji => ji a))

theorem Ladder.trans (a : G.le i j) (b : G.le j k) : G.le i k := Fits.trans a b

theorem Ladder.left (a : G.le i j) (b : G.lt j k) : G.lt i k :=
  fun c => b (Fits.trans c a)

theorem Ladder.right (a : G.lt i j) (b : G.le j k) : G.lt i k :=
  fun c => a (Fits.trans b c)

theorem Ladder.strict (a : G.lt i j) (b : G.lt j k) : G.lt i k :=
  G.right a (G.weak b)

theorem Ladder.total (i j : I) : G.le i j ∨ G.le j i := Fits.total _ _

theorem Ladder.cases (a : G.le i j) : i = j ∨ G.lt i j := by
  by_cases b : G.le j i
  · exact Or.inl (G.antisym a b)
  exact Or.inr b

def Ladder.Next (i j : I) := G.lt i j ∧ ∀ k, G.lt i k → G.le j k

def Ladder.Available (i : I) := Fits (G.size i) Nat ∨ ∃ j, G.Next j i

theorem Ladder.nextBelow (lt : G.lt i j) : ∃ k, G.Next i k ∧ G.le k j := by
  let ⟨m,im,first⟩ := firstWitness G.ranks.1 (G.lt i) ⟨j,lt⟩
  have least (t : I) (it : G.lt i t) : G.le m t := G.notLess (fun tm => first _ tm it)
  exact ⟨m,⟨im,least⟩,least _ lt⟩

theorem Ladder.previous (next : G.Next i j) (lt : G.lt k j) : G.le k i :=
  G.notLess (fun ik => lt (next.2 _ ik))

theorem Ladder.bound (next : G.Next i j) (S : Type u) (small : ¬ Fits (G.size j) S) :
    Fits S (G.size i) := by
  cases Fits.total S Nat with
  | inl count => exact count.trans (G.infinite i)
  | inr inf =>
    let ⟨k,sk,ks⟩ := G.find j S inf small
    have kj : G.lt k j := fun jk => small (Fits.trans jk ks)
    exact sk.trans (G.previous next kj)

theorem Ladder.regularNext (next : G.Next i j) : RegularSize (G.size j) :=
  regularSuccessor (G.infinite i) next.1 (G.bound next)

theorem Ladder.higher (limit : ¬ G.Available j) (lt : G.lt i j) :
    ∃ k, G.lt i k ∧ G.Available k ∧ G.lt k j := by
  let ⟨k,next,kj⟩ := G.nextBelow lt
  have useK : G.Available k := Or.inr ⟨i,next⟩
  cases G.cases kj with
  | inl eq => exact False.elim (limit (eq ▸ useK))
  | inr less => exact ⟨k,next.1,useK,less⟩

theorem Ladder.room (limit : ¬ G.Available j) {S : Type u} (small : ¬ Fits (G.size j) S) :
    ∃ k, G.lt k j ∧ G.Available k ∧ Fits S (G.size k) := by
  cases Fits.total S Nat with
  | inl count =>
    let J := ULift.{u} Nat
    have inf : Fits Nat J := ⟨ULift.up,fun _ _ h => congrArg ULift.down h⟩
    have lift : Fits J Nat := ⟨ULift.down,fun x y eq => by cases x; cases y; exact congrArg ULift.up eq⟩
    have nocount : ¬ Fits (G.size j) Nat := fun c => limit (Or.inl c)
    let ⟨k,_,kj⟩ := G.find j J inf (fun f => nocount (f.trans lift))
    exact ⟨k,fun f => nocount (Fits.trans f (kj.trans lift)),
      Or.inl (kj.trans lift),count.trans (G.infinite k)⟩
  | inr inf =>
    let ⟨i,si,is'⟩ := G.find j S inf small
    let ⟨k,ik,useK,kj⟩ := G.higher limit (show G.lt i j from fun ji => small (Fits.trans ji is'))
    exact ⟨k,kj,useK,si.trans (G.weak ik)⟩

end Fishbone

-- schedule/Fishbone/Tickets.lean
/- Finite combinations and the successor step of the appointment lemma. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {P : Type u} {I : Type u} {L : Type v}
  {A B W : P → Prop} {G : Ladder I} {b d s : P → I} {i j k : I}

/-- Cardinal bound for the union of two possibly overlapping sets. -/
theorem Fits.cover (inf : Fits Nat L) (left : Fits (Subtype A) L)
    (right : Fits (Subtype B) L) (cover : ∀ x, W x → A x ∨ B x) :
    Fits (Subtype W) L := by
  let D := Subtype W
  let Z := Sum (Subtype A) (Subtype B)
  let read (z : Z) : P := Sum.casesOn z Subtype.val Subtype.val
  have lift (x : D) : ∃ z, read z = x.val := by
    cases cover _ x.property with
    | inl hx => exact ⟨Sum.inl ⟨_,hx⟩,rfl⟩
    | inr hx => exact ⟨Sum.inr ⟨_,hx⟩,rfl⟩
  let use' (x : D) := Classical.choose (lift x)
  have ok (x : D) : read (use' x) = x.val := Classical.choose_spec (lift x)
  apply Fits.trans _ (Fits.sumInto inf left right)
  exact ⟨use',fun x y eq => subEq ((ok x).symm.trans ((congrArg read eq).trans (ok y)))⟩

theorem Fits.mapFiber {Q : Type w} {map : P → Q} {target : Q → Prop}
    (inj : ∀ x y, A x → A y → map x = map y → x = y)
    (land : ∀ x, A x → target (map x)) :
    Fits (Subtype A) (Subtype target) := by
  refine ⟨fun x => ⟨map x.val,land _ x.property⟩,?_⟩
  intro x y eq
  have same := congrArg Subtype.val eq
  exact subEq (inj _ _ x.property y.property same)

theorem Fits.clear (none : ∀ x, ¬ W x) (Q : Type w) : Fits (Subtype W) Q :=
  ⟨fun x => False.elim (none _ x.property), fun x _ _ => False.elim (none _ x.property)⟩

structure SlotPlan (G : Ladder I) (b d : P → I) (W : P → Prop) (s : P → I) : Prop where
  valid : ∀ x, W x → G.Available (s x) ∧ G.le (b x) (s x) ∧ G.lt (s x) (d x)
  capacity : ∀ i, Fits {x // W x ∧ s x = i} (G.size i)

def CanPlan (G : Ladder I) (b d : P → I) (W : P → Prop) :=
  ∃ s, SlotPlan G b d W s

theorem CanPlan.merge (one : CanPlan G b d A) (two : CanPlan G b d B)
    (whole : ∀ x, W x → A x ∨ B x) : CanPlan G b d W := by
  let ⟨p,ok⟩ := one
  let ⟨q,valid⟩ := two
  have useSide (x : P) : ∃ i, W x → (A x ∧ p x = i) ∨ (B x ∧ q x = i) := by
    by_cases w : W x
    · cases whole _ w with
      | inl a => exact ⟨p x,fun _ => Or.inl ⟨a,rfl⟩⟩
      | inr e => exact ⟨q x,fun _ => Or.inr ⟨e,rfl⟩⟩
    exact ⟨p x,fun h => False.elim (w h)⟩
  let use' (x : P) := Classical.choose (useSide x)
  have sel (x : P) (wx : W x) :
      (A x ∧ p x = use' x) ∨ (B x ∧ q x = use' x) := Classical.choose_spec (useSide x) wx
  refine ⟨use',?_,?_⟩
  · intro x wx
    cases sel _ wx with
    | inl a => rw [← a.2]; exact ok.valid _ a.1
    | inr e => rw [← e.2]; exact valid.valid _ e.1
  · intro i
    apply Fits.cover (G.infinite i) (ok.capacity i) (valid.capacity i)
    intro x hx
    rw [← hx.2]
    exact sel _ hx.1

theorem CanPlan.direct (fit : Fits (Subtype W) (G.size i)) (use' : G.Available i)
    (each : ∀ x, W x → G.le (b x) i ∧ G.lt i (d x)) : CanPlan G b d W := by
  refine ⟨fun _ => i,fun _ h => ⟨use',each _ h⟩,?_⟩
  intro j
  by_cases eq : i = j
  · rw [← eq]
    exact (Fits.subset (fun _ h => h.1)).trans fit
  exact Fits.clear (fun _ h => eq h.2) _

theorem Ladder.sameTicket (G : Ladder I) {k : I} (x y : G.size k)
    (eq : (⟨k,x⟩ : Sigma G.size) = ⟨k,y⟩) : x = y := by
  have same (a b : Sigma G.size) (e : a = b) : HEq a.snd b.snd := by
    cases e
    exact HEq.rfl
  exact eq_of_heq (same _ _ eq)

def Ticket (G : Ladder I) (i j : I) (t : Sigma G.size) :=
  G.Available t.fst ∧ G.le i t.fst ∧ G.le t.fst j

theorem Ladder.tickets (G : Ladder I) (bi : G.le i j) (useI : G.Available i) :
    Wide (G.size j) (Ticket G i j) := by
  have many (k : I) (good : G.Available k) (ik : G.le i k) (kj : G.le k j) :
      Wide (G.size k) (Ticket G i j) :=
    ⟨fun x => ⟨k,x⟩,G.sameTicket,fun _ => ⟨good,ik,kj⟩⟩
  by_cases yes : G.Available j
  · exact many j yes bi (G.refl _)
  apply Classical.byContradiction
  intro small
  let ⟨k,kj,_,fit⟩ := G.room yes
    (show ¬ Fits (G.size j) (Subtype (Ticket G i j)) from fun h => small (Wide.iffFits.mpr h))
  have ik := Fits.trans (Wide.iffFits.mp (many i useI (G.refl _) bi)) fit
  let ⟨r,kr,useR,rj⟩ := G.higher yes kj
  exact kr (Fits.trans (Wide.iffFits.mp (many r useR (G.trans ik (G.weak kr)) (G.weak rj))) fit)

theorem Ladder.fiberTickets (G : Ladder I) (i : I) :
    Fits {t : Sigma G.size // t.fst = i} (G.size i) := by
  have each (t : {v : Sigma G.size // v.fst = i}) :
      ∃ x : G.size i, (⟨i,x⟩ : Sigma G.size) = t.val := by
    cases t with
    | mk t eq =>
      cases t with
      | mk j y =>
        have same : j = i := eq
        cases same
        exact ⟨y,rfl⟩
  let D := {v : Sigma G.size // v.fst = i}
  let use' (t : D) := Classical.choose (each t)
  have ok (t : D) : (⟨i,use' t⟩ : Sigma G.size) = t.val := Classical.choose_spec (each t)
  exact ⟨use',fun x y eq =>
    subEq ((ok x).symm.trans ((congrArg (fun v => (⟨i,v⟩ : Sigma G.size)) eq).trans (ok y)))⟩

theorem CanPlan.belowNext (fit : Fits (Subtype W) (G.size i))
    (each : ∀ x, W x → G.Available (b x) ∧ G.le (b x) i ∧ G.lt i (d x)) :
    CanPlan G b d W := by
  let ⟨t,sep,good⟩ := chooseScaled (fun a : Subtype W => Ticket G (b a.val) i) fit
    (fun a => G.tickets (each _ a.property).2.1 (each _ a.property).1)
  have extend (x : P) : ∃ j, ∀ hx : W x, (t ⟨x,hx⟩).fst = j := by
    by_cases w : W x
    · exact ⟨(t ⟨x,w⟩).fst,fun _ => rfl⟩
    exact ⟨i,fun h => False.elim (w h)⟩
  let use' (x : P) := Classical.choose (extend x)
  have eq (x : P) (hx : W x) : (t ⟨x,hx⟩).fst = use' x := Classical.choose_spec (extend x) hx
  refine ⟨use',?_,?_⟩
  · intro x wx
    rw [← eq x wx]
    have hit := good ⟨x,wx⟩
    exact ⟨hit.1,hit.2.1,G.left hit.2.2 (each _ wx).2.2⟩
  · intro j
    apply Fits.trans _ (G.fiberTickets j)
    refine ⟨fun a => ⟨t ⟨a.val,a.property.1⟩,(eq _ _).trans a.property.2⟩,?_⟩
    intro a e same
    have tickets := congrArg Subtype.val same
    have identical := sep _ _ tickets
    have values := congrArg Subtype.val identical
    exact subEq values

def Admitted (G : Ladder I) (b d : P → I) (W : P → Prop) (k : I) :=
  ∀ x, W x → G.Available (b x) ∧ G.lt (b x) (d x) ∧ G.le (d x) k

def Light (G : Ladder I) (b d : P → I) (W : P → Prop) (k : I) :=
  ∀ i j, G.lt i j → G.le j k →
    ¬ Wide (G.size j) (fun x => W x ∧ G.le (d x) j ∧ G.le (b x) i)

theorem Light.sub (light : Light G b d W k) (sub : ∀ x, A x → W x) (le : G.le i k) :
    Light G b d A i := fun j r jr ri many => light j r jr (G.trans ri le)
  (many.mono (fun _ h => ⟨sub _ h.1,h.2⟩))

theorem CanPlan.atNext (next : G.Next i j) (valid : Admitted G b d W j)
    (light : Light G b d W j)
    (prior : ∀ A : P → Prop, Admitted G b d A i → Light G b d A i → CanPlan G b d A) :
    CanPlan G b d W := by
  let A (x : P) := W x ∧ G.le (d x) i
  let B (x : P) := W x ∧ G.lt i (d x)
  have old : CanPlan G b d A :=
    prior A (fun x a => ⟨(valid x a.1).1,(valid x a.1).2.1,a.2⟩)
      (light.sub (fun _ a => a.1) (G.weak next.1))
  have all (x : P) (wx : W x) := G.previous next (G.right (valid _ wx).2.1 (valid _ wx).2.2)
  have fit : Fits (Subtype B) (G.size i) := by
    apply G.bound next
    intro large
    exact light i j next.1 (G.refl _) ((Wide.iffFits.mpr large).mono
      (fun x hx => ⟨hx.1,(valid x hx.1).2.2,all x hx.1⟩))
  have later := CanPlan.belowNext (G := G) (b := b) (d := d) fit
    (fun x hx => ⟨(valid _ hx.1).1,all x hx.1,hx.2⟩)
  apply old.merge later
  intro x wx
  by_cases early : G.le (d x) i
  · exact Or.inl ⟨wx,early⟩
  exact Or.inr ⟨wx,early⟩

end Fishbone

-- schedule/Fishbone/Leaders.lean
/- Cofinal leaders for a limit bound. Greedy disjoint intervals avoid
   a separate cofinality construction or continuity assumptions. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P I : Type u} {A W : P → Prop} {G : Ladder I}
  {b d : P → I} {i k : I} {h : I → I} {C : I → Prop}

structure Leaders (G : Ladder I) (k : I) (h : I → I) (C : I → Prop) : Prop where
  low : ∀ x, C x → G.lt x k
  apart : ∀ i j, C i → C j → G.lt i j → G.lt (h i) j
  above : ∀ i, G.lt i k → ∃ j, C j ∧ G.le i j

theorem leaderSet (limit : ¬ G.Available k)
    (advance : ∀ i, G.lt i k → G.lt i (h i) ∧ G.lt (h i) k) :
    ∃ C, Leaders G k h C := by
  let rule (i : I) (before : ∀ j, G.lt j i → Prop) :=
    G.lt i k ∧ ¬ ∃ j, ∃ e : G.lt j i, before j e ∧ G.le i (h j)
  have wf : WellFounded G.lt := G.ranks.1
  let C := wf.fix (C := fun _ => Prop) rule
  have test (i : I) : C i ↔ G.lt i k ∧ ¬ ∃ j, G.lt j i ∧ C j ∧ G.le i (h j) := by
    have eq := wf.fix_eq (C := fun _ => Prop) rule i
    have r : C i ↔ G.lt i k ∧ ¬ ∃ j, ∃ _ : G.lt j i, C j ∧ G.le i (h j) := Iff.of_eq eq
    refine ⟨fun e => ⟨(r.mp e).1,?_⟩,fun e => r.mpr ⟨e.1,?_⟩⟩
    · intro bad
      let ⟨j,lt,yes,hit⟩ := bad
      exact (r.mp e).2 ⟨j,lt,yes,hit⟩
    · intro bad
      let ⟨j,lt,yes,hit⟩ := bad
      exact e.2 ⟨j,lt,yes,hit⟩
  have cover (x : I) (lt : G.lt x k) : ∃ y, C y ∧ G.le y x ∧ G.le x (h y) := by
    by_cases early : ∃ j, G.lt j x ∧ C j ∧ G.le x (h j)
    · let ⟨j,jx,cj,xj⟩ := early
      exact ⟨j,cj,G.weak jx,xj⟩
    exact ⟨x,(test _).mpr ⟨lt,early⟩,G.refl _,G.weak (advance _ lt).1⟩
  have apart (i j : I) (ci : C i) (cj : C j) (ij : G.lt i j) : G.lt (h i) j :=
    fun bad => ((test _).mp cj).2 ⟨i,ij,ci,bad⟩
  refine ⟨C,⟨fun _ ci => ((test _).mp ci).1,apart,?_⟩⟩
  intro x lt
  let ⟨i,ci,_,xi⟩ := cover x lt
  let ⟨t,it,_,tk⟩ := G.higher limit (advance i ((test i).mp ci).1).2
  let ⟨j,cj,_,tj⟩ := cover t tk
  have ij : G.lt i j := by
    intro ji
    cases G.cases ji with
    | inl eq =>
      have ti : G.le t (h i) := eq ▸ tj
      exact it ti
    | inr ji' =>
      have top := G.weak (advance i ((test i).mp ci).1).1
      exact it (G.trans tj (G.trans (G.weak (apart _ _ cj ci ji')) top))
  exact ⟨j,cj,G.trans xi (G.weak (apart _ _ ci cj ij))⟩

structure Envelope (G : Ladder I) (b : P → I) (W : P → Prop) (k : I) (h : I → I) : Prop where
  works : ∀ i, G.lt i k → G.lt i (h i) ∧ G.lt (h i) k ∧ G.Available (h i) ∧
    Fits {x // W x ∧ G.le (b x) i} (G.size (h i))

theorem envelope (limit : ¬ G.Available k) (valid : Admitted G b d W k)
    (light : Light G b d W k) : ∃ h, Envelope G b W k h := by
  have build (i : I) : ∃ j, G.lt i k → G.lt i j ∧ G.lt j k ∧ G.Available j ∧
      Fits {x // W x ∧ G.le (b x) i} (G.size j) := by
    by_cases ik : G.lt i k
    · let S (x : P) := W x ∧ G.le (b x) i
      have small : ¬ Fits (G.size k) (Subtype S) := by
        intro many
        apply light i k ik (G.refl _)
        exact (Wide.iffFits.mpr many).mono (fun x h => ⟨h.1,(valid x h.1).2.2,h.2⟩)
      let ⟨m,mk,_,fit⟩ := G.room limit small
      cases G.total i m with
      | inl im =>
        let ⟨j,mj,useJ,jk⟩ := G.higher limit mk
        exact ⟨j,fun _ => ⟨G.left im mj,jk,useJ,fit.trans (G.weak mj)⟩⟩
      | inr mi =>
        let ⟨j,ij,useJ,jk⟩ := G.higher limit ik
        exact ⟨j,fun _ => ⟨ij,jk,useJ,fit.trans (G.trans mi (G.weak ij))⟩⟩
    exact ⟨k,fun bad => False.elim (ik bad)⟩
  exact ⟨fun i => Classical.choose (build i),⟨fun i => Classical.choose_spec (build i)⟩⟩

def Grouped (G : Ladder I) (b : P → I) (W : P → Prop) (C : I → Prop)
    (tag : P → I) := ∀ x, W x → C (tag x) ∧ G.le (b x) (tag x) ∧
      ∀ j, C j → G.lt j (tag x) → G.lt j (b x)

theorem Leaders.groups (lead : Leaders G k h C) (valid : Admitted G b d W k) :
    ∃ tag, Grouped G b W C tag := by
  have each (x : P) : ∃ i, W x → C i ∧ G.le (b x) i ∧
      ∀ j, C j → G.lt j i → G.lt j (b x) := by
    by_cases wx : W x
    · have low := G.right (valid x wx).2.1 (valid x wx).2.2
      let ⟨i,⟨ci,bi⟩,first⟩ := firstWitness G.ranks.1 (fun j => C j ∧ G.le (b x) j)
        (lead.above _ low)
      exact ⟨i,fun _ => ⟨ci,bi,fun j cj ji bad => first j ji ⟨cj,bad⟩⟩⟩
    exact ⟨k,fun h => False.elim (wx h)⟩
  exact ⟨fun x => Classical.choose (each x),fun x => Classical.choose_spec (each x)⟩

theorem Fits.oneGroup {L : Type u} (tag : P → I) (uniform : ∀ x y, A x → A y → tag x = tag y)
    (each : ∀ i, Fits {x // A x ∧ tag x = i} L) : Fits (Subtype A) L := by
  by_cases some : ∃ x, A x
  · let ⟨z,hz⟩ := some
    exact (Fits.subset (fun x hx => ⟨hx,uniform x z hx hz⟩)).trans (each (tag z))
  exact Fits.clear (fun x hx => some ⟨x,hx⟩) _

theorem Leaders.twoGroups (lead : Leaders G k h C) {tag : P → I}
    (group : Grouped G b W C tag) (use' : P → I)
    (reach : ∀ x, W x → G.le (b x) (use' x) ∧ G.le (use' x) (h (tag x)))
    (cap : ∀ i, C i → ∀ j, Fits {x // (W x ∧ tag x = i) ∧ use' x = j} (G.size j))
    (j : I) : Fits {x // W x ∧ use' x = j} (G.size j) := by
  let charged (x : P) := W x ∧ use' x = j
  have bound (D : P → Prop) (sub : ∀ x, D x → charged x)
      (earlier : ∀ x y, D x → D y → G.lt (tag x) (tag y) → False) :
      Fits (Subtype D) (G.size j) := by
    apply Fits.oneGroup tag
    · intro x y dx dy
      exact G.antisym (G.notLess (earlier y x dy dx)) (G.notLess (earlier x y dx dy))
    intro i
    by_cases ci : C i
    · apply Fits.trans _ (cap i ci j)
      exact Fits.subset (fun x hx => ⟨⟨(sub _ hx.1).1,hx.2⟩,(sub _ hx.1).2⟩)
    exact Fits.clear (W := fun x => D x ∧ tag x = i) (fun x hx => ci (hx.2 ▸ (group x (sub x hx.1).1).1)) _
  let D (x : P) := charged x ∧ G.le (tag x) j
  let E (x : P) := charged x ∧ G.lt j (tag x)
  have early : Fits (Subtype D) (G.size j) := by
    apply bound _ (fun _ h => h.1)
    intro x y dx dy xy
    have apart := lead.apart _ _ (group _ dx.1.1).1 (group _ dy.1.1).1 xy
    have end' : G.le j (h (tag x)) := dx.1.2 ▸ (reach _ dx.1.1).2
    exact apart (G.trans dy.2 end')
  have late : Fits (Subtype E) (G.size j) := by
    apply bound _ (fun _ h => h.1)
    intro x y dx dy xy
    have below := (group _ dy.1.1).2.2 _ (group _ dx.1.1).1 xy
    have start : G.le (b y) j := dy.1.2 ▸ (reach _ dy.1.1).1
    exact dx.2 (G.trans (G.weak below) start)
  apply Fits.cover (G.infinite j) early late
  intro x cx
  by_cases yes : G.le (tag x) j
  · exact Or.inl ⟨cx,yes⟩
  exact Or.inr ⟨cx,yes⟩

end Fishbone

-- schedule/Fishbone/Appointment.lean
/- Cardinal appointments with multiplicity. At a limit, group by
   the first leader at or above the start and cap group deadlines at
   the successor of its envelope. This yields at most two contributors
   per level, with no appeal to regularity of the limit. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P I : Type u} {A W : P → Prop} {G : Ladder I}
  {b d : P → I} {i k : I} {h : I → I} {C : I → Prop}

def PriorPlans (G : Ladder I) (b : P → I) (k : I) :=
  ∀ j, G.lt j k → ∀ d : P → I, ∀ W : P → Prop,
    Admitted G b d W j → Light G b d W j → CanPlan G b d W

/-- All requests of one group start no later than i and there are
    at most m of them, i ≤ m. Truncation does not violate the load
    test at the new bound m+, and changes nothing strictly below it. -/
theorem truncatePlan (limit : ¬ G.Available k) (prior : PriorPlans G b k)
    (valid : Admitted G b d W k) (light : Light G b d W k)
    {m : I} (mk : G.lt m k) (small : Fits (Subtype W) (G.size m))
    (early : ∀ x, W x → G.le (b x) m) :
    ∃ s, SlotPlan G b d W s ∧ ∀ x, W x → G.le (s x) m := by
  let ⟨j,next,jk⟩ := G.nextBelow mk
  have less : G.lt j k := by
    cases G.cases jk with
    | inl eq => exact False.elim (limit (Or.inr ⟨m,eq ▸ next⟩))
    | inr lt => exact lt
  have choose (x : P) :
      ∃ y, (y = d x ∨ y = j) ∧ G.le y j ∧ G.le y (d x) := by
    cases G.total (d x) j with
    | inl le => exact ⟨d x,Or.inl rfl,le,G.refl _⟩
    | inr ge => exact ⟨j,Or.inr rfl,G.refl _,ge⟩
  let cut (x : P) := Classical.choose (choose x)
  have desc (x : P) : (cut x = d x ∨ cut x = j) ∧ G.le (cut x) j ∧ G.le (cut x) (d x) :=
    Classical.choose_spec (choose x)
  have ok : Admitted G b cut W j := by
    intro x wx
    refine ⟨(valid x wx).1,?_,(desc _).2.1⟩
    cases (desc x).1 with
    | inl eq => rw [eq]; exact (valid _ wx).2.1
    | inr eq => rw [eq]; exact G.left (early _ wx) next.1
  have load : Light G b cut W j := by
    intro r t rt tj big
    cases G.cases tj with
    | inl eq =>
      cases eq
      exact next.1 ((Wide.iffFits.mp (big.mono (A := W) (fun _ a => a.1))).trans small)
    | inr lt =>
      apply light r t rt (G.trans tj jk)
      apply big.mono
      intro x hx
      refine ⟨hx.1,?_,hx.2.2⟩
      cases (desc x).1 with
      | inl eq => exact eq ▸ hx.2.1
      | inr eq => exact False.elim (lt (show G.le j t from eq ▸ hx.2.1))
  let ⟨s,plan⟩ := prior j less cut W ok load
  refine ⟨s,⟨?_,plan.capacity⟩,?_⟩
  · intro x wx
    let ⟨use',start,stop⟩ := plan.valid _ wx
    exact ⟨use',start,G.right stop (desc _).2.2⟩
  · intro x wx
    exact G.previous next (G.right (plan.valid _ wx).2.2 (desc _).2.1)

theorem CanPlan.atLimit (limit : ¬ G.Available k) (prior : PriorPlans G b k)
    (valid : Admitted G b d W k) (light : Light G b d W k) : CanPlan G b d W := by
  let ⟨h,env⟩ := envelope limit valid light
  let ⟨C,lead⟩ := leaderSet limit (h := h) (fun i ik =>
    ⟨(env.works i ik).1,(env.works i ik).2.1⟩)
  let ⟨tag,groups⟩ := lead.groups valid
  let layer (i : I) (x : P) := W x ∧ tag x = i
  have each (i : I) : ∃ s, C i →
      SlotPlan G b d (layer i) s ∧ ∀ x, layer i x → G.le (s x) (h i) := by
    by_cases ci : C i
    · let ⟨ih,hk,_,cap⟩ := env.works i (lead.low i ci)
      have before (x : P) (hx : layer i x) : G.le (b x) i :=
        hx.2 ▸ (groups _ hx.1).2.1
      have fit : Fits (Subtype (layer i)) (G.size (h i)) :=
        (Fits.subset (fun x hx => ⟨hx.1,before x hx⟩)).trans cap
      let ⟨p,ok⟩ := truncatePlan (W := layer i) limit prior (fun x hx => valid x hx.1)
        (light.sub (fun _ hx => hx.1) (G.refl _)) hk fit
        (fun x hx => G.trans (before x hx) (G.weak ih))
      exact ⟨p,fun _ => ok⟩
    exact ⟨b,fun bad => False.elim (ci bad)⟩
  let plan (i : I) := Classical.choose (each i)
  have good (i : I) (ci : C i) :
      SlotPlan G b d (layer i) (plan i) ∧ ∀ x, layer i x → G.le (plan i x) (h i) :=
    Classical.choose_spec (each i) ci
  let main (x : P) := plan (tag x) x
  have hit (x : P) (wx : W x) := (good _ (groups _ wx).1).1.valid x ⟨wx,rfl⟩
  refine ⟨main,hit,lead.twoGroups groups main ?_ ?_⟩
  · intro x wx
    exact ⟨(hit x wx).2.1,(good _ (groups _ wx).1).2 _ ⟨wx,rfl⟩⟩
  · intro i ci j
    apply Fits.trans _ ((good _ ci).1.capacity j)
    apply Fits.subset
    intro x hx
    refine ⟨hx.1,?_⟩
    have eq := hx.2
    show plan i x = j
    rw [← hx.1.2]
    exact eq

theorem appointment (valid : Admitted G b d W k)
    (light : Light G b d W k) : CanPlan G b d W := by
  let goal (j : I) := ∀ e : P → I, ∀ U : P → Prop, Admitted G b e U j →
    Light G b e U j → CanPlan G b e U
  have each (j : I) : goal j := by
    apply G.ranks.1.induction (C := goal) j
    intro t prior e U ok load
    by_cases available : G.Available t
    · cases available with
      | inl count =>
        have none (x : P) (hx : U x) : False :=
          (G.right (ok x hx).2.1 (ok x hx).2.2) (count.trans (G.infinite _))
        exact ⟨e,fun x h => False.elim (none _ h),fun _ =>
          Fits.clear (fun x h => none x h.1) _⟩
      | inr next =>
        let ⟨i,step⟩ := next
        exact CanPlan.atNext step ok load (prior i step.1 e)
    exact CanPlan.atLimit available prior ok load
  exact each k d W valid light

end Fishbone

-- ports/Fishbone/PortBase.lean
/- Signed cuts, their sides, and predecessor compatibility. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {P : Type u} {L : Type v} {M : Type w} {O : Poset P}

abbrev Port (P : Type u) := Sum (P → Prop) (P → Prop)

def Floor (O : Poset P) : Port P → P → Prop
  | .inl D => D
  | .inr T => Upper O.dual T

def Roof (O : Poset P) : Port P → P → Prop
  | .inl D => Upper O D
  | .inr T => T

def IsPort (L : Type v) (O : Poset P) : Port P → Prop
  | .inl D => Rising L O D ∧ Fits (Subtype D) L ∧
      ∀ z, D z → (¬ Wide L (fun y => O.le y z)) ∧ (¬ Wide L (fun y => D y ∧ ¬ O.le z y))
  | .inr T => Rising L O.dual T ∧ ¬ Wide L (Upper O.dual T)

def Initial (O : Poset P) (J : P → Prop) := ∀ x y, O.le x y → J y → J x

def Within (J : P → Prop) : Port P → Prop
  | .inl D => ∀ x, D x → J x
  | .inr T => ∃ x, T x ∧ J x

def Compatible (O : Poset P) (p q : Port P) :=
  (∀ x, Floor O p x → Floor O q x) ∧ (∀ x, Roof O q x → Roof O p x) ∧
  (∀ T, p = .inr T → p = q ∨ ∃ x, T x ∧ Floor O q x)

variable {p q r : Port P} {T J : P → Prop}

theorem IsPort.initial (h : IsPort L O p) : Initial O (Floor O p) := by
  cases p with
  | inl D => exact fun _ _ le hy => h.1.down le hy
  | inr T => exact fun _ _ le hy z hz => O.trans le (hy z hz)

theorem IsPort.up (h : IsPort L O p) {x y : P} (le : O.le x y) (hx : Roof O p x) :
    Roof O p y := by
  cases p with
  | inl D => exact fun z hz => O.trans (hx z hz) le
  | inr T => exact h.1.down le hx

theorem floorRoof (O : Poset P) (p : Port P) {x y : P} (dx : Floor O p x) (ty : Roof O p y) :
    O.le x y := by
  cases p with
  | inl D => exact ty x dx
  | inr T => exact dx y ty

theorem IsPort.disjoint (h : IsPort L O p) (inf : Fits Nat L)
    {x : P} (d : Floor O p x) (t : Roof O p x) : False := by
  cases p with
  | inl D => exact h.1.avoids inf d t
  | inr T => exact h.1.avoids inf t d

theorem IsPort.sparse (h : IsPort L O p) {z : P} (hz : Floor O p z) :
    ¬ Wide L (fun y => O.le y z) := by
  cases p with
  | inl D => exact (h.2.2 z hz).1
  | inr T => exact fun w => h.2 (w.mono (fun x le => h.initial x z le hz))

theorem IsPort.fits (h : IsPort L O p) : Fits (Subtype (Floor O p)) L := by
  cases p with
  | inl D => exact h.2.1
  | inr T => exact (Smaller.ofNot (fun big => h.2 (Wide.iffFits.mpr big))).1

theorem Rising.filled (h : Rising L O T) {x : P} (hx : T x) :
    Wide L (fun y => T y ∧ O.le x y) := by
  let ⟨U, hu, sp⟩ := h
  let ⟨a, ha, lea⟩ := (sp x).mp hx
  exact (hu.tail a ha).mono (fun y hy =>
    ⟨(sp y).mpr ⟨y, hy.1, O.refl y⟩, O.trans lea hy.2⟩)

theorem Rising.large (h : Rising L O T) : Wide L T := by
  let ⟨x, hx⟩ := h.nonempty
  exact (h.filled hx).mono (fun _ hy => hy.1)

theorem Within.lower (w : Within J p) (init : Initial O J) :
    ∀ x, Floor O p x → J x := by
  cases p with
  | inl D => exact w
  | inr T =>
    let ⟨a, ha, ja⟩ := w
    exact fun x hx => init x a (hx a ha) ja

theorem Within.compatible (w : Within (Floor O q) p) (hq : IsPort M O q)
    (hp : IsPort L O p) : Compatible O p q := by
  refine ⟨w.lower hq.initial, ?_, ?_⟩
  · intro x hx
    cases p with
    | inl D => exact fun y hy => floorRoof O q (w y hy) hx
    | inr T =>
      let ⟨a, ha, da⟩ := w
      exact hp.up (floorRoof O q da hx) ha
  · intro T eq
    cases eq
    exact Or.inr w

theorem Compatible.refl (O : Poset P) (p : Port P) : Compatible O p p :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ => Or.inl rfl⟩

theorem Compatible.trans (h : Compatible O p q) (k : Compatible O q r) : Compatible O p r := by
  refine ⟨fun x dx => k.1 x (h.1 x dx), fun x tx => h.2.1 x (k.2.1 x tx), ?_⟩
  intro T eq
  cases h.2.2 T eq with
  | inl e => cases e; exact k.2.2 T eq
  | inr hit =>
    let ⟨x, hx, dx⟩ := hit
    exact Or.inr ⟨x, hx, k.1 x dx⟩

end Fishbone

-- ports/Fishbone/MinimalSupport.lean
/- Finite minimization of the set of colors with many members.
   Used twice: arbitrary initial segments and selected lower sides. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {P : Type u} {L : Type v} {C : Type w} {O : Poset P} {J : P → Prop}

def FullColor (L : Type v) (f : P → C) (J : P → Prop) (i : C) :=
  Wide L (fun x => J x ∧ f x = i)

theorem supportList (L : Type v) (f : P → C) (ok : (P → Prop) → Prop)
    (xs : List C) (seed : ok J) :
    ∃ B, ok B ∧ (∀ x, B x → J x) ∧
      ∀ U, ok U → (∀ x, U x → B x) → ∀ i, i ∈ xs → FullColor L f B i → FullColor L f U i := by
  induction xs generalizing J with
  | nil =>
    refine ⟨J, seed, fun _ h => h, ?_⟩
    intro U _ _ i mem
    cases mem
  | cons i xs ih =>
    by_cases drop : ∃ V, ok V ∧ (∀ x, V x → J x) ∧ ¬ FullColor L f V i
    · let ⟨V, v, vj, few⟩ := drop
      let ⟨B, b, bv, best⟩ := ih v
      refine ⟨B, b, fun x h => vj x (bv x h), ?_⟩
      intro U a ub j mem big
      cases mem with
      | head => exact False.elim (few (Wide.mono big (fun x h => ⟨bv x h.1, h.2⟩)))
      | tail _ t => exact best U a ub j t big
    · let ⟨B, b, bj, best⟩ := ih seed
      refine ⟨B, b, bj, ?_⟩
      intro U a ub j mem big
      cases mem with
      | head =>
        apply Classical.byContradiction
        exact fun few => drop ⟨U, a, fun x h => bj x (ub x h), few⟩
      | tail _ t => exact best U a ub j t big

theorem minimalSupport (L : Type v) (f : P → C) (fin : HasListing C)
    (ok : (P → Prop) → Prop) (seed : ok J) :
    ∃ B, ok B ∧ (∀ x, B x → J x) ∧
      ∀ U, ok U → (∀ x, U x → B x) → ∀ i, FullColor L f B i → FullColor L f U i := by
  let ⟨xs, cover⟩ := fin
  let ⟨B, b, sub, best⟩ := supportList L f ok xs seed
  exact ⟨B, b, sub, fun U a ub i => best U a ub i (cover i)⟩

theorem Wide.without {A B : P → Prop} (many : Wide L A) (inf : Fits Nat L)
    (few : ¬ Wide L B) : Wide L (fun x => A x ∧ ¬ B x) := by
  refine Or.elim (Wide.split (A:=B) (B:=fun x => A x ∧ ¬ B x) many inf ?_) (fun h => False.elim (few h)) (fun h => h)
  intro x hx
  by_cases h : B x
  · exact Or.inl h
  · exact Or.inr ⟨hx,h⟩

theorem Initial.upper (O : Poset P) (T : P → Prop) : Initial O (Upper O.dual T) :=
  fun _ _ le hy z hz => O.trans le (hy z hz)

theorem Fits.ofFew {U : P → Prop} (few : ¬ Wide L U) : Fits (Subtype U) L :=
  (Smaller.ofNot (fun big => few (Wide.iffFits.mpr big))).1

end Fishbone

-- ports/Fishbone/FirstPort.lean
/- The first port inside an arbitrary wide initial segment. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P : Type u} {L : Type v} {O : Poset P} {J C U : P → Prop} {n : Nat}

/-- A downward span generated by a chain with small full prefixes has
    size at most the scale: an arbitrary injection into the generator
    is cofinal, so its lower cones suffice. -/
theorem thinSpan (inf : Fits Nat L) (chain : IsChain O U) (big : Wide L U)
    (sparse : ∀ x, U x → ¬ Wide L (fun y => O.le y x)) :
    Fits (Subtype (Span O U)) L := by
  let ⟨f,sep,into⟩ := big
  let sets := fun i : L => fun x => O.le x (f i)
  have cover : ∀ x, Span O U x → ∃ i, sets i x := by
    intro x hx
    let ⟨z,hz,le⟩ := hx
    apply Classical.byContradiction
    intro no
    refine sparse z hz ⟨f,sep,?_⟩
    intro i
    cases chain (f i) z (into i) hz with
    | inl l => exact l
    | inr l => exact False.elim (no ⟨i, O.trans le l⟩)
  exact (Fits.subset cover).trans (unionBound inf (Fits.refl L) sets
    (fun i => Fits.ofFew (sparse (f i) (into i))))

def Samples (L : Type v) (O : Poset P) (J C : P → Prop) :=
  ∀ A, Initial O A → (∀ x, A x → J x) → Wide L A → Wide L (fun x => C x ∧ A x)

def LightPrefix (L : Type v) (O : Poset P) (C : P → Prop) (x : P) :=
  C x ∧ ¬ Wide L (fun y => C y ∧ O.le y x)

theorem risingFirst (inf : Fits Nat L) (init : Initial O J)
    (chain : IsChain O C) (sub : ∀ x, C x → J x) (dense : Samples L O J C)
    (big : Wide L (LightPrefix L O C)) :
    ∃ p, IsPort L O p ∧ Within J p := by
  let I := LightPrefix L O C
  let D := Span O I
  have line : IsChain O I := fun x y hx hy => chain x y hx.1 hy.1
  have thick : Thick L O I := by
    refine ⟨big.inhabited inf, line, ?_⟩
    intro x hx
    apply (big.without inf hx.2).mono
    intro y hy
    refine ⟨hy.1, ?_⟩
    cases line x y hx hy.1 with
    | inl l => exact l
    | inr l => exact False.elim (hy.2 ⟨hy.1.1,l⟩)
  have rise : Rising L O D := ⟨I, thick, fun _ => Iff.rfl⟩
  have inc : ∀ x, D x → J x := by
    intro x hx
    let ⟨z,hz,le⟩ := hx
    exact init x z le (sub z hz.1)
  have sparse : ∀ z, D z → ¬ Wide L (fun y => O.le y z) := by
    intro z hz w
    let ⟨u,hu,zu⟩ := hz
    have many := dense (fun y => O.le y z) (fun _ _ xy yz => O.trans xy yz)
      (fun x xz => init x z xz (inc z hz)) w
    exact hu.2 (many.mono (fun y hy => ⟨hy.1, O.trans hy.2 zu⟩))
  have bounded : Fits (Subtype D) L := thinSpan inf line big
    (fun u hu => sparse u ⟨u,hu,O.refl u⟩)
  refine ⟨.inl D, ⟨rise, bounded, ?_⟩, inc⟩
  intro z hz
  refine ⟨sparse z hz, ?_⟩
  intro w
  let ⟨u,hu,zu⟩ := hz
  have many := dense (fun y => D y ∧ ¬ O.le z y)
    (fun _ _ xy hy => ⟨rise.down xy hy.1, fun zx => hy.2 (O.trans zx xy)⟩)
    (fun x hx => inc x hx.1) w
  apply hu.2
  apply many.mono
  intro y hy
  refine ⟨hy.1, ?_⟩
  cases chain y u hy.1 hu.1 with
  | inl l => exact l
  | inr l => exact False.elim (hy.2.2 (O.trans zu l))

theorem fallingFirst (inf : Fits Nat L) (init : Initial O J)
    (chain : IsChain O C) (sub : ∀ x, C x → J x) (dense : Samples L O J C)
    (big : Wide L C) (few : ¬ Wide L (LightPrefix L O C)) :
    ∃ p, IsPort L O p ∧ Within J p := by
  let V := fun x => C x ∧ ¬ LightPrefix L O C x
  let T := Span O.dual V
  have many : Wide L V := big.without inf few
  let ⟨u,hu⟩ := many.inhabited inf
  have thick : Thick L O.dual V := by
    refine ⟨⟨u,hu⟩, fun x y hx hy => chain y x hy.1 hx.1, ?_⟩
    intro x hx
    have below : Wide L (fun y => C y ∧ O.le y x) :=
      Classical.byContradiction (fun no => hx.2 ⟨hx.1,no⟩)
    exact (below.without inf few).mono (fun y hy => ⟨⟨hy.1.1,hy.2⟩,hy.1.2⟩)
  have rise : Rising L O.dual T := ⟨V, thick, fun _ => Iff.rfl⟩
  have tu : T u := ⟨u,hu,O.refl u⟩
  refine ⟨.inr T, ⟨rise, ?_⟩, ⟨u,tu,sub u hu.1⟩⟩
  intro large
  have sample := dense _ (Initial.upper O T)
    (fun x hx => init x u (hx u tu) (sub u hu.1)) large
  apply few
  apply sample.mono
  intro x hx
  exact Classical.byContradiction (fun light =>
    rise.avoids inf ⟨x,⟨hx.1,light⟩,O.refl x⟩ hx.2)

theorem firstPort (width : WidthLE O n) (inf : Fits Nat L)
    (init : Initial O J) (big : Wide L J) : ∃ p, IsPort L O p ∧ Within J p := by
  let ⟨f,color⟩ := width.colors
  let ok := fun A => Initial O A ∧ Wide L A
  let ⟨B, b, bj, best⟩ := minimalSupport L f (finListing n) ok (J := J) ⟨init,big⟩
  let ⟨i, many⟩ := b.2.someColor inf f (finListing n)
  let C := fun x => B x ∧ f x = i
  have chain : IsChain O C := fun x y hx hy => color x y (hx.2.trans hy.2.symm)
  have sub : ∀ x, C x → B x := fun _ h => h.1
  have dense : Samples L O B C := by
    intro A a ab w
    exact Wide.mono (best A ⟨a,w⟩ ab i many) (fun x hx => ⟨⟨ab x hx.1,hx.2⟩,hx.1⟩)
  have found : ∃ p, IsPort L O p ∧ Within B p := by
    by_cases large : Wide L (LightPrefix L O C)
    · exact risingFirst inf b.1 chain sub dense large
    · exact fallingFirst inf b.1 chain sub dense many large
  let ⟨p, h, w⟩ := found
  refine ⟨p,h,?_⟩
  cases p with
  | inl D => exact fun x hx => bj x (w x hx)
  | inr T =>
    let ⟨x,hx,bx⟩ := w
    exact ⟨x,hx,bj x bx⟩

end Fishbone

-- ports/Fishbone/PortColors.lean
/- A signed port is determined by any one of its generating colors. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P : Type u} {L : Type v} {O : Poset P} {D T E : P → Prop} {n : Nat}
  {f : P → Fin n} {c : Fin n} {p q : Port P}

def Paint (L : Type v) (O : Poset P) (f : P → Fin n) (c : Fin n) : Port P → Prop
  | .inl D => GeneratedIn L O f D c
  | .inr T => GeneratedIn L O.dual f T c

theorem IsPort.paint (h : IsPort L O p) (inf : Fits Nat L) (f : P → Fin n) :
    ∃ c, Paint L O f c p := by
  cases p with
  | inl D => exact h.1.color inf f (finListing n)
  | inr T => exact h.1.color inf f (finListing n)

theorem GeneratedIn.side (g : GeneratedIn L O f D c) (colors : Colors O f)
    {x : P} (hx : f x = c) : D x ∨ Upper O D x := by
  by_cases yes : D x
  · exact Or.inl yes
  let ⟨U,_,sp,paint⟩ := g
  apply Or.inr
  intro y hy
  let ⟨u,hu,yu⟩ := (sp y).mp hy
  cases colors u x ((paint u hu).trans hx.symm) with
  | inl ux => exact O.trans yu ux
  | inr xu => exact False.elim (yes ((sp x).mpr ⟨u,hu,xu⟩))

theorem Colors.reverse (colors : Colors O f) : Colors O.dual f :=
  fun x y h => colors y x h.symm

theorem paintFloor (h : IsPort L O p) (paint : Paint L O f c p)
    (colors : Colors O f) {x : P} (hx : f x = c)
    (few : ¬ Wide L (fun y => O.le y x)) : Floor O p x := by
  cases p with
  | inl D =>
    cases GeneratedIn.side paint colors hx with
    | inl yes => exact yes
    | inr top => exact False.elim (few (h.1.large.mono top))
  | inr T =>
    cases GeneratedIn.side paint colors.reverse hx with
    | inl yes => exact False.elim (few ((h.1.filled yes).mono (fun _ a => a.2)))
    | inr low => exact low

theorem paintRoof (h : IsPort L O p) (paint : Paint L O f c p)
    (colors : Colors O f) {x : P} (hx : f x = c)
    (big : Wide L (fun y => O.le y x)) : Roof O p x := by
  cases p with
  | inl D =>
    cases GeneratedIn.side paint colors hx with
    | inl yes => exact False.elim (h.sparse yes big)
    | inr top => exact top
  | inr T =>
    cases GeneratedIn.side paint colors.reverse hx with
    | inl yes => exact yes
    | inr low => exact False.elim (h.sparse low big)

theorem riseSubset (h : IsPort L O (.inl D)) (paint : Paint L O f c (.inl D))
    (k : IsPort L O q) (other : Paint L O f c q) (colors : Colors O f) :
    ∀ x, D x → Floor O q x := by
  let ⟨U,_,sp,shade⟩ := paint
  intro x hx
  let ⟨y,hy,xy⟩ := (sp x).mp hx
  exact k.initial x y xy (paintFloor k other colors (shade y hy) (h.sparse (sp.member hy)))

theorem fallSubset (h : IsPort L O (.inr T)) (paint : Paint L O f c (.inr T))
    (k : IsPort L O q) (other : Paint L O f c q) (colors : Colors O f) :
    ∀ x, T x → Roof O q x := by
  let ⟨U,_,sp,shade⟩ := paint
  intro x hx
  let ⟨y,hy,yx⟩ := (sp x).mp hx
  exact k.up yx (paintRoof k other colors (shade y hy)
    ((h.1.filled (sp.member hy)).mono (fun _ a => a.2)))

theorem paintDistinct (h : IsPort L O (.inl D)) (paint : Paint L O f c (.inl D))
    (k : IsPort L O (.inr T)) (other : Paint L O f c (.inr T)) (colors : Colors O f) :
    False := k.2 (h.1.large.mono (riseSubset h paint k other colors))

theorem paintUnique (h : IsPort L O p) (paint : Paint L O f c p)
    (k : IsPort L O q) (other : Paint L O f c q) (colors : Colors O f) : p = q := by
  cases p with
  | inl D =>
    cases q with
    | inl E => exact congrArg Sum.inl ((subsets P).antisymm
        (riseSubset h paint k other colors) (riseSubset k other h paint colors))
    | inr T => exact False.elim (paintDistinct h paint k other colors)
  | inr T =>
    cases q with
    | inl D => exact False.elim (paintDistinct k other h paint colors)
    | inr E => exact congrArg Sum.inr ((subsets P).antisymm
        (fallSubset h paint k other colors) (fallSubset k other h paint colors))

theorem finitePorts (width : WidthLE O n) (inf : Fits Nat L) :
    HasListing (Subtype (IsPort L O)) := by
  let ⟨f,colors⟩ := width.colors
  let ⟨xs,cover⟩ := finListing n
  apply Fits.listedOfNoNat
  intro hit
  let ⟨g,sep⟩ := hit
  let c := fun i => Classical.choose ((g i).property.paint inf f)
  refine noListedInjection xs c ?_ (fun i => cover (c i))
  intro i j eq
  have left : Paint L O f (c i) (g i).val :=
    Classical.choose_spec ((g i).property.paint inf f)
  have right : Paint L O f (c i) (g j).val :=
    eq.symm ▸ Classical.choose_spec ((g j).property.paint inf f)
  exact sep i j (subEq (paintUnique (g i).property left (g j).property right colors))

end Fishbone

-- ports/Fishbone/SelectedPort.lean
/- A selected falling port with a small lower side, unless a rising
   port already exists in this order. No descent through arbitrary
   cardinals is needed: minimize the surviving color support again. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P : Type u} {L : Type v} {O : Poset P} {n : Nat} {S : (P → Prop) → Prop}
  {J T F : P → Prop} {f : P → Fin n} {c : Fin n}

def Boundary (O : Poset P) (S : (P → Prop) → Prop) (J : P → Prop) :=
  (∀ x, J x) ∨ ∃ B, S B ∧ J = Upper O.dual B

theorem Boundary.initial (b : Boundary O S J) : Initial O J := by
  cases b with
  | inl all => exact fun x _ _ _ => all x
  | inr h =>
    let ⟨B, _, eq⟩ := h
    exact eq.symm ▸ Initial.upper O B

theorem Boundary.decrease (b : Boundary O S J) (sel : Selected L O.dual S)
    (meet : ∃ x, T x ∧ J x) (chosen : S F) (avoid : ¬ Before O.dual F T) :
    ∀ x, Upper O.dual F x → J x := by
  cases b with
  | inl all => exact fun x _ => all x
  | inr h =>
    let ⟨B, sb, eq⟩ := h
    subst J
    have before : Before O.dual B T := meet
    cases sel.line F B chosen sb with
    | inl same => exact False.elim (avoid (same.symm ▸ before))
    | inr both =>
      cases both with
      | inl fb => exact False.elim (avoid (fb.trans before (sel.real _ sb)))
      | inr bf =>
        exact fun x hx y hy => hx y (bf.incl (sel.real _ chosen) y hy)

theorem GeneratedIn.fullBelow (g : GeneratedIn L O.dual f T c)
    (init : Initial O J) (meet : ∃ x, T x ∧ J x) : FullColor L f J c := by
  let ⟨U,th,sp,paint⟩ := g
  let ⟨x,tx,jx⟩ := meet
  let ⟨z,hz,zx⟩ := (sp x).mp tx
  exact (th.tail z hz).mono (fun y hy =>
    ⟨init y x (O.trans hy.2 zx) jx, paint y hy.1⟩)

theorem GeneratedIn.blocked (g : GeneratedIn L O.dual f T c)
    (colors : Colors O f) (few : ¬ Wide L (Upper O.dual T))
    (avoid : ¬ Before O.dual F T) : ¬ FullColor L f (Upper O.dual F) c := by
  intro many
  apply few
  apply Wide.mono many
  intro x hx
  cases g.side colors.reverse hx.2 with
  | inl tx => exact False.elim (avoid ⟨x,tx,hx.1⟩)
  | inr dx => exact dx

theorem selectedFirst (width : WidthLE O n) (inf : Fits Nat L)
    (sel : Selected L O.dual S) (space : Fits L P) :
    (∃ D, IsPort L O (.inl D)) ∨ (∃ T, IsPort L O (.inr T) ∧ S T) := by
  let ⟨f,colors⟩ := width.colors
  let ok := fun J => Boundary O S J ∧ Wide L J
  have seed : ok (fun _ => True) := by
    let ⟨e,sep⟩ := space
    exact ⟨Or.inl (fun _ => trivial), e, sep, fun _ => trivial⟩
  let ⟨J, good, _, best⟩ := minimalSupport L f (finListing n) ok seed
  let ⟨p,h,w⟩ := firstPort width inf good.1.initial good.2
  cases p with
  | inl D => exact Or.inl ⟨D,h⟩
  | inr T =>
    apply Or.inr
    by_cases st : S T
    · exact ⟨T, h, st⟩
    let ⟨F,sf,avoid,_⟩ := sel.missing T h.1 st
    refine ⟨F, ⟨sel.real _ sf, ?_⟩, sf⟩
    intro many
    let ⟨c,g⟩ := h.1.color inf f (finListing n)
    have okF : ok (Upper O.dual F) := ⟨Or.inr ⟨F,sf,rfl⟩,many⟩
    have dec := good.1.decrease sel w sf avoid
    exact g.blocked colors h.2 avoid (best _ okF dec c (g.fullBelow good.1.initial w))

end Fishbone

-- ports/Fishbone/Panels.lean
/- Row assignments on a subset of a common ambient order. The function
   outside the subset carries no information. Galleries are whole rows
   with a specified property, indexed by their fixed point. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P : Type u} {L : Type v} {O : Poset P} {A B J V : P → Prop}
  {r s : P → P} {t : Subtype J → Subtype J} {n : Nat}

structure Panel (O : Poset P) (J : P → Prop) (r : P → P) : Prop where
  stays : ∀ x, J x → J (r x)
  idem : ∀ x, J x → r (r x) = r x
  chain : ∀ x y, J x → J y → O.le (r x) (r y) ∨ O.le (r y) (r x)
  anti : ∀ x y, J x → J y → r x = r y → O.le x y → x = y

def Gallery (J : P → Prop) (r : P → P) (V : P → Prop) (c : P) :=
  J c ∧ Fixed r c ∧ ∀ x, J x → r x = c → V x

theorem Panel.dual (p : Panel O J r) : Panel O.dual J r :=
  ⟨p.stays,p.idem,fun x y hx hy => p.chain y x hy hx,
    fun x y hx hy eq le => (p.anti y x hy hx eq.symm le).symm⟩

theorem Panel.trim (p : Panel O J r) (inc : ∀ x, A x → J x)
    (stable : ∀ x, A x → A (r x)) : Panel O A r :=
  ⟨stable,fun x hx => p.idem x (inc x hx),
    fun x y hx hy => p.chain x y (inc x hx) (inc y hy),
    fun x y hx hy => p.anti x y (inc x hx) (inc y hy)⟩

theorem Gallery.trim {c : P} (row : Gallery J r V c) (inc : ∀ x, A x → J x)
    (ok : ∀ x, V x → A x) : Gallery A r V c :=
  ⟨ok c (row.2.2 c row.1 row.2.1),row.2.1,
    fun x hx => row.2.2 x (inc x hx)⟩

theorem Gallery.mono {c : P} (row : Gallery J r V c) (inc : ∀ x, V x → A x) :
    Gallery J r A c := ⟨row.1,row.2.1,fun x hx eq => inc x (row.2.2 x hx eq)⟩

theorem Represents.panel (rep : Represents (O.induced J) t) :
    ∃ r, Panel O J r ∧ ∀ x : Subtype J, r x.val = (t x).val := by
  let ⟨r,inside,_⟩ := splitMap J (fun x => (t x).val) (fun x => x.val)
  refine ⟨r,⟨?_,?_,?_,?_⟩,inside⟩
  · intro x hx
    exact (inside ⟨x,hx⟩).symm ▸ (t ⟨x,hx⟩).property
  · intro x hx
    have eq : r x = (t ⟨x,hx⟩).val := inside ⟨x,hx⟩
    rw [eq]
    exact (inside _).trans (congrArg Subtype.val (rep.idem _))
  · intro x y hx hy
    have ex : r x = (t ⟨x,hx⟩).val := inside ⟨x,hx⟩
    have ey : r y = (t ⟨y,hy⟩).val := inside ⟨y,hy⟩
    rw [ex,ey]
    exact rep.chain _ _
  · intro x y hx hy eq le
    exact congrArg Subtype.val (rep.anti ⟨x,hx⟩ ⟨y,hy⟩
      (subEq ((inside ⟨x,hx⟩).symm.trans (eq.trans (inside ⟨y,hy⟩)))) le)

theorem Panel.induced (p : Panel O J r) :
    ∃ t, Represents (O.induced J) t ∧ ∀ x : Subtype J, (t x).val = r x.val :=
  ⟨fun x => ⟨r x.val, p.stays x.val x.property⟩,
    ⟨fun x => subEq (p.idem _ x.property),
     fun x y => p.chain _ _ x.property y.property,
     fun x y eq le => subEq (p.anti _ _ x.property y.property (congrArg Subtype.val eq) le)⟩,
    fun _ => rfl⟩

theorem SolvedWidth.panel {M : Type u} (solved : SolvedWidth n M) (width : WidthLE O n)
    (fit : Fits (Subtype J) M) : ∃ r, Panel O J r := by
  let ⟨t,rep⟩ := solved _ _ (width.induced J) fit
  let ⟨r,h,_⟩ := rep.panel
  exact ⟨r,h⟩

theorem fromWhole (agree : ∀ x : Subtype J, r x.val = (t x).val) (V : P → Prop)
    (big : Wide L (Whole t (fun a => V a.val))) : Wide L (Gallery J r V) := by
  let ⟨f,sep,into⟩ := big
  refine ⟨fun i => (f i).val.val, fun i j eq => sep i j (subEq (subEq eq)), ?_⟩
  intro i
  let c := (f i).val
  refine ⟨c.property,(agree c).trans (congrArg Subtype.val (f i).property),?_⟩
  intro x hx eq
  exact into i ⟨x,hx⟩ (subEq ((agree _).symm.trans eq))

theorem toWhole (agree : ∀ x : Subtype J, (t x).val = r x.val) (V : P → Prop)
    (big : Wide L (Gallery J r V)) : Wide L (Whole t (fun a => V a.val)) := by
  let ⟨f,sep,into⟩ := big
  let g := fun i => (⟨f i,(into i).1⟩ : Subtype J)
  have fix : ∀ i, Fixed t (g i) :=
    fun i => subEq ((agree (g i)).trans (into i).2.1)
  refine ⟨fun i => ⟨g i,fix i⟩, ?_, ?_⟩
  · intro i j eq
    exact sep i j (congrArg (fun x : Subtype (Fixed t) => x.val.val) eq)
  · intro i x eq
    exact (into i).2.2 x.val x.property ((agree x).symm.trans (congrArg Subtype.val eq))

def Divided (O : Poset P) (A J : P → Prop) :=
  ∀ x y, A x → J y → ¬ A y → O.le x y ∨ O.le y x

theorem Panel.paste (left : Panel O A r) (right : Panel O (fun x => J x ∧ ¬ A x) s)
    (sub : ∀ x, A x → J x) (sep : Divided O A J) :
    ∃ f, Panel O J f ∧ (∀ x, A x → f x = r x) ∧ (∀ x, ¬ A x → f x = s x) := by
  let ⟨f,l,k⟩ := splitMap A (fun x => r x.val) (fun x => s x.val)
  have go : ∀ x, A x → f x = r x := fun x hx => l ⟨x,hx⟩
  have no : ∀ x, ¬ A x → f x = s x := fun x hx => k ⟨x,hx⟩
  have eitherSide (x : P) (jx : J x) : J (f x) ∧ (A (f x) ↔ A x) := by
    by_cases ax : A x
    · rw [go x ax]
      exact ⟨sub _ (left.stays _ ax), fun _ => ax, left.stays x⟩
    · rw [no x ax]
      let ⟨jy,ay⟩ := right.stays _ ⟨jx,ax⟩
      exact ⟨jy, fun h => False.elim (ay h), fun h => False.elim (ax h)⟩
  refine ⟨f,⟨fun x hx => (eitherSide x hx).1,?_,?_,?_⟩,go,no⟩
  · intro x jx
    by_cases ax : A x
    · rw [go x ax, go _ (left.stays x ax)]
      exact left.idem x ax
    · rw [no x ax, no _ (right.stays x ⟨jx,ax⟩).2]
      exact right.idem x ⟨jx,ax⟩
  · intro x y jx jy
    by_cases ax : A x
    · rw [go x ax]
      by_cases ay : A y
      · rw [go y ay]
        exact left.chain _ _ ax ay
      · exact sep _ _ (left.stays _ ax) (eitherSide _ jy).1
          (fun h => ay ((eitherSide _ jy).2.mp h))
    · by_cases ay : A y
      · exact Or.elim (sep _ _ ((eitherSide _ jy).2.mpr ay) (eitherSide _ jx).1
          (fun h => ax ((eitherSide _ jx).2.mp h))) Or.inr Or.inl
      · rw [no x ax,no y ay]
        exact right.chain _ _ ⟨jx,ax⟩ ⟨jy,ay⟩
  · intro x y jx jy eq le
    have iff : A x ↔ A y :=
      ((eitherSide _ jx).2.symm.trans (show A (f x) ↔ A (f y) from eq ▸ Iff.rfl)).trans (eitherSide _ jy).2
    by_cases ax : A x
    · have ay := iff.mp ax
      exact left.anti _ _ ax ay ((go x ax).symm.trans (eq.trans (go y ay))) le
    · have ay : ¬ A y := fun h => ax (iff.mpr h)
      exact right.anti _ _ ⟨jx,ax⟩ ⟨jy,ay⟩ ((no x ax).symm.trans (eq.trans (no y ay))) le

theorem Gallery.extend {c : P} (row : Gallery A r V c) (p : Panel O J s)
    (sub : ∀ x, A x → J x) (agree : ∀ x, A x → s x = r x)
    (sep : Divided O A J) : Gallery J s V c := by
  have jc := sub c row.1
  have fix : s c = c := (agree c row.1).trans row.2.1
  refine ⟨jc,fix,?_⟩
  intro x jx eq
  have ax : A x := by
    apply Classical.byContradiction
    intro nx
    cases sep c x row.1 jx nx with
    | inl le => exact nx ((p.anti _ _ jc jx (fix.trans eq.symm) le) ▸ row.1)
    | inr le => exact nx ((p.anti _ _ jx jc (eq.trans fix.symm) le).symm ▸ row.1)
  exact row.2.2 x ax ((agree _ ax).symm.trans eq)

end Fishbone

-- ports/Fishbone/Summand.lean
/- A small initial summand inside a wide port at a successor scale.
   Close a seed under all failures to lie above a seed point. This takes
   countably many stages, even when the predecessor scale is singular. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {P : Type u} {L : Type v} {Q : Type w} {O : Poset P} {A J : P → Prop}

theorem Fits.covered (f : Q → P) (cover : ∀ x, A x → ∃ q, f q = x) :
    Fits (Subtype A) Q := by
  let g := fun x : Subtype A => Classical.choose (cover _ x.property)
  have eq (x : Subtype A) : f (g x) = x.val := Classical.choose_spec (cover _ x.property)
  exact ⟨g,fun x y e => subEq ((eq x).symm.trans ((congrArg f e).trans (eq y)))⟩

theorem Wide.pick (big : Wide L J) :
    ∃ A, (∀ x, A x → J x) ∧ Wide L A ∧ Fits (Subtype A) L := by
  let ⟨f,sep,into⟩ := big
  let A := fun x => ∃ i, f i = x
  refine ⟨A,?_,⟨f,sep,fun i => ⟨i,rfl⟩⟩,Fits.covered f (fun _ h => h)⟩
  intro x hx
  let ⟨i,eq⟩ := hx
  exact eq ▸ into i

def Defects (O : Poset P) (J A : P → Prop) (y : P) := ∃ x : Subtype A, J y ∧ ¬ O.le x.val y

theorem defectsFit (inf : Fits Nat L)
    (few : ∀ x, J x → Fits {y // J y ∧ ¬ O.le x y} L)
    (sub : ∀ x, A x → J x) (small : Fits (Subtype A) L) :
    Fits (Subtype (Defects O J A)) L :=
  unionBound inf small (fun x : Subtype A => fun y => J y ∧ ¬ O.le x.val y)
    (fun x => few _ (sub _ x.property))

theorem initialSummand (inf : Fits Nat L) (init : Initial O J) (big : Wide L J)
    (few : ∀ x, J x → Fits {y // J y ∧ ¬ O.le x y} L) :
    ∃ A, (∀ x, A x → J x) ∧ Initial O A ∧ Wide L A ∧ Fits (Subtype A) L ∧
      ∀ x y, A x → J y → ¬ A y → O.le x y := by
  let ⟨B,sub,bMany,bFit⟩ := big.pick
  let stages := Nat.rec (motive := fun _ => P → Prop) B (fun _ => Defects O J)
  let A := fun x => ∃ n, stages n x
  have step (n : Nat) : (∀ x, stages n x → J x) ∧ Fits (Subtype (stages n)) L := by
    induction n with
    | zero => exact ⟨sub,bFit⟩
    | succ n ih =>
      refine ⟨?_, defectsFit inf few ih.1 ih.2⟩
      intro x hx
      let ⟨_,jx,_⟩ := (show Defects O J (stages n) x from hx)
      exact jx
  have inc : ∀ x, A x → J x := by
    intro x hx
    let ⟨i,hi⟩ := hx
    exact (step i).1 _ hi
  have before : ∀ x y, A x → J y → ¬ A y → O.le x y := by
    intro x y hx jy ny
    let ⟨i,hi⟩ := hx
    exact Classical.byContradiction (fun no => ny ⟨Nat.succ i,show Defects O J (stages i) y from ⟨⟨x,hi⟩,jy,no⟩⟩)
  refine ⟨A, inc, ?_, bMany.mono (fun _ h => ⟨0,h⟩),
    unionBound inf inf stages (fun i => (step i).2), before⟩
  intro x y xy ay
  apply Classical.byContradiction
  intro nx
  have yx := before y x ay (init x y xy (inc _ ay)) nx
  exact nx ((O.antisymm yx xy) ▸ ay)

variable {I : Type u} {G : Ladder I} {i j : I} {q : Port P}

theorem portSummand (next : G.Next i j) (h : IsPort (G.size j) O q)
    (many : Wide (G.size i) (Floor O q)) :
    ∃ A, (∀ x, A x → Floor O q x) ∧ Initial O A ∧ Wide (G.size i) A ∧
      Fits (Subtype A) (G.size i) ∧ ∀ x y, A x → Floor O q y → ¬ A y → O.le x y := by
  apply initialSummand (G.infinite i) h.initial many
  intro x hx
  apply G.bound next
  intro fit
  cases q with
  | inl D => exact (h.2.2 x hx).2 (Wide.iffFits.mpr fit)
  | inr T => exact h.2 ((Wide.iffFits.mpr fit).mono (fun _ a => a.1))

end Fishbone

-- ports/Fishbone/Extension.lean
/- Extend a port from a nonempty initial summand to the ambient order. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {P : Type u} {L : Type v} {O : Poset P} {A : P → Prop}
  {D T : Subtype A → Prop} {x : P}

def Extension (O : Poset P) {A : P → Prop} (D : Subtype A → Prop) (x : P) :=
  ∃ y : Subtype A, D y ∧ O.le x y.val

theorem Extension.member {y : Subtype A} (hy : D y) (O : Poset P) :
    Extension O D y.val := ⟨y,hy,O.refl _⟩

theorem Extension.inside (ext : Extension O D x) (init : Initial O A) : A x := by
  let ⟨y,_,xy⟩ := ext
  exact init x _ xy y.property

theorem Rising.trace (h : Rising L (O.induced A) D) {y : Subtype A}
    (ext : Extension O D y.val) : D y := by
  let ⟨z,hz,yz⟩ := ext
  exact h.down yz hz

theorem Rising.extend (h : Rising L (O.induced A) D) : Rising L O (Extension O D) := by
  let ⟨U,th,sp⟩ := h
  refine ⟨_,th.image (inducedEmbeds O A),?_⟩
  intro x
  constructor
  · intro hx
    let ⟨y,hy,xy⟩ := hx
    let ⟨z,hz,yz⟩ := (sp y).mp hy
    exact ⟨z.val,⟨z,hz,rfl⟩,O.trans xy yz⟩
  · intro hx
    let ⟨y,⟨z,hz,eq⟩,xy⟩ := hx
    exact ⟨z,sp.member hz,eq.symm ▸ xy⟩

theorem Wide.pullInside {J : P → Prop} (big : Wide L J) (inc : ∀ x, J x → A x) :
    Wide L (fun y : Subtype A => J y.val) :=
  big.pull Subtype.val (fun x hx => ⟨⟨x,inc x hx⟩,rfl⟩)

theorem extendRise (init : Initial O A) (h : IsPort L (O.induced A) (.inl D)) :
    IsPort L O (.inl (Extension O D)) := by
  refine ⟨h.1.extend,?_,?_⟩
  · have cover : ∀ x, Extension O D x → ∃ y : Subtype D, y.val.val = x := by
      intro z hz
      let a : Subtype A := ⟨z,hz.inside init⟩
      exact ⟨⟨a,h.1.trace (y:=a) hz⟩,rfl⟩
    exact (Fits.covered (fun y : Subtype D => y.val.val) cover).trans h.2.1
  · intro z hz
    let a : Subtype A := ⟨z,hz.inside init⟩
    let ⟨low,bad⟩ := h.2.2 a (h.1.trace (y:=a) hz)
    refine ⟨fun w => low (w.pullInside (fun x xz => init x z xz a.property)),?_⟩
    intro w
    exact bad ((w.pullInside (fun _ hy => hy.1.inside init)).mono
      (fun y hy => ⟨h.1.trace hy.1,hy.2⟩))

theorem extendFall (init : Initial O A) (h : IsPort L (O.induced A) (.inr T)) :
    IsPort L O (.inr (Extension O.dual T)) := by
  have rise : Rising L (O.dual.induced A) T := h.1
  refine ⟨rise.extend, ?_⟩
  intro w
  let ⟨a,ha⟩ := rise.nonempty
  have sub : ∀ z, Upper O.dual (Extension O.dual T) z → A z :=
    fun z hz => init z a.val (hz _ (Extension.member ha O.dual)) a.property
  exact h.2 ((w.pullInside sub).mono (fun x hx y hy => hx _ (Extension.member hy O.dual)))

theorem Selected.protected {n : Nat} {K : Type u} {S : (P → Prop) → Prop}
    {T : P → Prop} (sel : Selected K O.dual S) (inT : S T)
    (width : WidthLE O n) (inf : Fits Nat K) (fits : Fits P K) (solved : SolvedWidth n K) :
    ∃ r, Represents O r ∧ (∀ x, T x → T (r x)) ∧
      ∀ x, T x → Wide K (Whole r (fun y => T y ∧ O.le y x)) := by
  have pieces : ∀ t, ∃ r, Represents (atomOrder O.dual S t) r :=
    fun t => solved _ _ (width.dual.atom S t) (fits.atom O.dual S t)
  let ⟨r,rep⟩ := glueAtoms pieces
  let ⟨s,h,_,fixed,supply⟩ := sel.restore width.dual inf rep (fits.restrict _)
    (fits.restrict T) (fun _ => ⟨T,inT⟩) Subtype.val (fun b => b.property)
  refine ⟨s,h.dual,?_, fun x hx => supply ⟨x,hx⟩⟩
  intro x hx
  let ⟨c,eq,_⟩ := (fixed (s x)).mp (h.idem x)
  have core : Core O.dual S (s x) := eq ▸ c.property
  cases core T inT with
  | inl yes => exact yes
  | inr low => exact (h.anti x (s x) (h.idem x).symm (low x hx)) ▸ hx

end Fishbone

-- ports/Fishbone/PortSupply.lean
/- Protect rows for marked falling ends, then adjoin a separated
   remainder. The greater-member test applies to all of the extended
   filter, not only points inside the initial summand. -/
set_option autoImplicit false
namespace Fishbone
universe u v w
variable {P : Type u} {O : Poset P} {A B J T : P → Prop} {n : Nat}
  {L : Type v} {M : Type w} {U : P → Prop}

theorem Wide.weaken (many : Wide M U) (le : Fits L M) : Wide L U :=
  Wide.iffFits.mpr (le.trans (Wide.iffFits.mp many))

theorem Rising.weaken (h : Rising M O U) (le : Fits L M) : Rising L O U := by
  let ⟨V,th,sp⟩ := h
  exact ⟨V,⟨th.seed,th.chain,fun x hx => (th.tail x hx).weaken le⟩,sp⟩

def BelowRows (L : Type v) (O : Poset P) (T J : P → Prop) :=
  ∃ r, Panel O (fun y => T y ∧ J y) r ∧
    ∀ x, T x → Wide L (Gallery (fun y => T y ∧ J y) r (fun y => O.le y x))

theorem BelowRows.expand {K : Type u} (rows : BelowRows L O T A)
    (width : WidthLE O n) (solved : SolvedWidth n K) (small : Fits (Subtype J) K)
    (sub : ∀ x, A x → J x) (div : Divided O A J) :
    BelowRows L O T J := by
  let B := fun y => T y ∧ A y
  let D := fun y => T y ∧ J y
  have inc : ∀ x, B x → D x := fun x h => ⟨h.1,sub x h.2⟩
  have apart : Divided O B D :=
    fun x y hx hy no => div _ _ hx.2 hy.2 (fun h => no ⟨hy.1,h⟩)
  let ⟨r,p,wide⟩ := rows
  have cap : Fits {x // D x ∧ ¬ B x} K :=
    (Fits.subset (fun _ h => h.1.2)).trans small
  let ⟨s,t⟩ := solved.panel width cap
  let ⟨g,h,agree,_⟩ := p.paste t inc apart
  exact ⟨g,h,fun x hx => (wide x hx).mono (fun _ row => row.extend h inc agree apart)⟩

theorem protectedInside {K : Type u} {F : Subtype A → Prop}
    {S : (Subtype A → Prop) → Prop}
    (sel : Selected K (O.induced A).dual S) (chosen : S F) (width : WidthLE O n)
    (inf : Fits Nat K) (fits : Fits (Subtype A) K) (solved : SolvedWidth n K) :
    BelowRows K O (Extension O.dual F) A := by
  let T := Extension O.dual F
  let B := fun y => T y ∧ A y
  let ⟨s,h,closed,rows⟩ := sel.protected chosen (width.induced A) inf fits solved
  let ⟨r,p,agree⟩ := h.panel
  have rise : Rising K (O.dual.induced A) F := sel.real F chosen
  have stable : ∀ y, B y → B (r y) := by
    intro y hy
    let a : Subtype A := ⟨y,hy.2⟩
    have fa : F a := rise.trace (y:=a) hy.1
    have eq : r y = (s a).val := agree a
    exact ⟨eq.symm ▸ Extension.member (closed a fa) O.dual, p.stays y hy.2⟩
  refine ⟨r,p.trim (A:=B) (fun _ h => h.2) stable,?_⟩
  intro x hx
  let ⟨a,fa,ax⟩ := hx
  let V := fun y => B y ∧ O.le y x
  have many : Wide K (Gallery A r V) := by
    apply fromWhole agree V
    apply (rows a fa).mono
    intro c hc y eq
    let ⟨fy,ya⟩ := hc y eq
    exact ⟨⟨Extension.member fy O.dual,y.property⟩,O.trans ya ax⟩
  exact many.mono (fun _ row =>
    (row.trim (A:=B) (fun _ h => h.2) (fun _ h => h.1)).mono (fun _ h => h.2))

variable {I : Type u} {G : Ladder I} {i j k : I} {p q r : Port P}

def Follows (G : Ladder I) (O : Poset P) (i j : I) (p q : Port P) :=
  Compatible O p q ∧ (G.Next i j → ∀ T, p = .inr T → p ≠ q →
    BelowRows (G.size i) O T (Floor O q))

theorem Follows.trans (ij : G.lt i j) (jk : G.lt j k)
    (h : Follows G O i j p q) (l : Follows G O j k q r) : Follows G O i k p r :=
  ⟨h.1.trans l.1,fun ik => False.elim (jk (ik.2 j ij))⟩

theorem Follows.identical (G : Ladder I) (O : Poset P) (i j : I) (p : Port P) :
    Follows G O i j p p :=
  ⟨Compatible.refl O p,fun _ _ _ no => False.elim (no rfl)⟩

theorem nextPort (width : WidthLE O n) (next : G.Next i j) (h : IsPort (G.size j) O q)
    (si : SolvedWidth n (G.size i)) (sj : SolvedWidth n (G.size j))
    (many : Wide (G.size i) (Floor O q)) :
    ∃ p, IsPort (G.size i) O p ∧ Follows G O i j p q := by
  let inf := G.infinite i
  let ⟨A,sub,init,big,small,before⟩ := portSummand next h many
  let ⟨S,sel⟩ := selectEnds (width.induced A).dual inf (leftGreedy n)
  cases selectedFirst (width.induced A) inf sel (Wide.iffFits.mp big) with
  | inl hit =>
    let ⟨D,ok⟩ := hit
    have inside : Within (Floor O q) (.inl (Extension O D)) :=
      fun x hx => sub x (hx.inside init)
    exact ⟨_,extendRise init ok,inside.compatible h (extendRise init ok),fun _ _ eq => by cases eq⟩
  | inr hit =>
    let ⟨F,ok,sf⟩ := hit
    let ⟨a,fa⟩ := ok.1.nonempty
    have inside : Within (Floor O q) (.inr (Extension O.dual F)) :=
      ⟨a.val,Extension.member fa O.dual, sub _ a.property⟩
    refine ⟨_,extendFall init ok,inside.compatible h (extendFall init ok),?_⟩
    intro _ T eq _
    cases eq
    exact (protectedInside sel sf width inf small si).expand width sj h.fits sub
      (fun x y ax dy ny => Or.inl (before x y ax dy ny))

theorem predecessorPort (width : WidthLE O n) (ij : G.lt i j) (h : IsPort (G.size j) O q)
    (si : SolvedWidth n (G.size i)) (sj : SolvedWidth n (G.size j)) :
    ∃ p, IsPort (G.size i) O p ∧ Follows G O i j p q := by
  by_cases many : Wide (G.size i) (Floor O q)
  · by_cases next : G.Next i j
    · exact nextPort width next h si sj many
    let ⟨p,hp,w⟩ := firstPort width (G.infinite i) h.initial many
    exact ⟨p,hp,w.compatible h hp,fun yes => False.elim (next yes)⟩
  · cases q with
    | inl D => exact False.elim (many (h.1.large.weaken (G.weak ij)))
    | inr T => exact ⟨.inr T,⟨h.1.weaken (G.weak ij),many⟩,Follows.identical _ _ _ _ (.inr T)⟩

end Fishbone

-- ports/Fishbone/Coherent.lean
/- Finite-valued inverse systems with transitive predecessor relations.
   Every point at a later index need only have some predecessor, not a
   unique one. Compactness is applied to pair tests. -/
set_option autoImplicit false
namespace Fishbone
universe u v
variable {I : Type u} {C : Type v} {R : I → I → Prop}
  {D : I → C → Prop} {F : I → I → C → C → Prop}

structure Steps (R : I → I → Prop) (D : I → C → Prop) (F : I → I → C → C → Prop) : Prop where
  start : ∀ i, ∃ c, D i c
  back : ∀ i j, R i j → ∀ y, D j y → ∃ x, D i x ∧ F i j x y
  step : ∀ i j k, R i j → R j k → ∀ x y z, F i j x y → F j k y z → F i k x z

theorem Ranks.irreflexive (ord : Ranks R) (i : I) : ¬ R i i := by
  apply ord.1.induction (C := fun j => ¬ R j j) i
  exact fun j ih h => ih j h h

theorem Ranks.firstHit (ord : Ranks R) (A : I → Prop) (hit : ∃ i, A i) :
    ∃ i, A i ∧ ∀ j, A j → i ≠ j → R i j := by
  let ⟨i,hi,first⟩ := firstWitness ord.1 A hit
  refine ⟨i,hi,?_⟩
  intro j hj ne
  cases ord.2 i j ne with
  | inl ij => exact ij
  | inr ji => exact False.elim (first j ji hj)

def InStep (R : I → I → Prop) (F : I → I → C → C → Prop) (A : I → Prop) (f : I → C) :=
  ∀ i j, A i → A j → R i j → F i j (f i) (f j)

theorem Steps.empty (s : Steps R D F) {A : I → Prop}
    (none : ∀ i j, A i → A j → R i j → False) :
    ∃ f : I → C, (∀ i, D i (f i)) ∧ InStep R F A f :=
  ⟨fun i => Classical.choose (s.start i), fun i => Classical.choose_spec (s.start i),
    fun i j ai aj ij => False.elim (none i j ai aj ij)⟩

theorem Steps.prepend (s : Steps R D F) (ord : Ranks R) {A : I → Prop} {a : I}
    (first : ∀ j, A j → a ≠ j → R a j) {f : I → C} (fit : ∀ i, D i (f i))
    (rest : InStep R F (fun i => A i ∧ i ≠ a) f) :
    ∃ g : I → C, (∀ i, D i (g i)) ∧ InStep R F A g := by
  let B := fun i => A i ∧ i ≠ a
  by_cases some : ∃ i, B i
  · let ⟨b,hb,min⟩ := ord.firstHit B some
    have ab := first b hb.1 (fun eq => hb.2 eq.symm)
    let ⟨x,hx,tie⟩ := s.back a b ab _ (fit b)
    let ⟨g,l,r⟩ := splitMap (fun i => i = a) (fun _ => x) (fun i => f i.val)
    have ga : g a = x := l ⟨a,rfl⟩
    have old : ∀ i, i ≠ a → g i = f i := fun i ne => r ⟨i,ne⟩
    refine ⟨g,?_,?_⟩
    · intro i
      by_cases eq : i = a
      · subst i
        exact ga.symm ▸ hx
      · exact (old i eq).symm ▸ fit i
    · intro i j ai aj ij
      have ne : j ≠ a := by
        intro eq
        subst j
        have ia : i ≠ a := fun e => ord.irreflexive _ (e ▸ ij)
        exact ord.irreflexive _ (ord.trans ij (first i ai (fun e => ia e.symm)))
      rw [old j ne]
      by_cases eq : i = a
      · subst i
        rw [ga]
        by_cases same : b = j
        · subst j
          exact tie
        have bj := min j ⟨aj,ne⟩ same
        exact s.step _ _ _ ab bj _ _ _ tie (rest _ _ hb ⟨aj,ne⟩ bj)
      · rw [old i eq]
        exact rest _ _ ⟨ai,eq⟩ ⟨aj,ne⟩ ij
  · apply s.empty
    intro i j ai aj ij
    have force (z : I) (az : A z) : z = a :=
      Classical.byContradiction (fun no => some ⟨z,az,no⟩)
    have eq := (force i ai).trans (force j aj).symm
    exact ord.irreflexive _ (eq ▸ ij)

theorem Steps.bounded (s : Steps R D F) (ord : Ranks R) (n : Nat) (A : I → Prop)
    (xs : List I) (covers : ∀ i, A i → i ∈ xs) (bound : xs.length < n) :
    ∃ f : I → C, (∀ i, D i (f i)) ∧ InStep R F A f := by
  induction n generalizing A xs with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ n ih =>
    by_cases hit : ∃ i, A i
    · let ⟨a,ha,first⟩ := ord.firstHit A hit
      let ⟨ys,short,cover⟩ := smallerCover (covers a ha)
      let ⟨f,fit,rest⟩ := ih (fun i => A i ∧ i ≠ a) ys
        (fun i hi => cover i (covers i hi.1) hi.2) (Nat.lt_of_lt_of_le short (Nat.le_of_lt_succ bound))
      exact s.prepend ord first fit rest
    · exact s.empty (fun i _ ai _ _ => hit ⟨i,ai⟩)

theorem Steps.compact (s : Steps R D F) (ord : Ranks R)
    (small : ∀ i, HasListing (Subtype (D i))) :
    ∃ f : I → C, (∀ i, D i (f i)) ∧ ∀ i j, R i j → F i j (f i) (f j) := by
  let dom := fun i => Subtype (D i)
  let ok := fun (c : I × I) (f : (i : I) → dom i) =>
    R c.1 c.2 → F c.1 c.2 (f c.1).val (f c.2).val
  have together : ∃ f, ∀ c, ok c f := by
    apply FiniteDomain.compact dom ok small
    · intro c
      refine ⟨[c.1,c.2],?_⟩
      intro f g agree h
      have a := agree c.1 (List.Mem.head _)
      have b := agree c.2 (List.Mem.tail _ (List.Mem.head _))
      dsimp only [ok]
      rw [←a,←b]
      exact h
    · intro cs
      let slots := cs.map Prod.fst ++ cs.map Prod.snd
      let ⟨f,fit,rest⟩ := s.bounded ord (slots.length + 1) (fun i => i ∈ slots)
        slots (fun _ h => h) (Nat.lt_succ_self _)
      refine ⟨fun i => ⟨f i,fit i⟩,?_⟩
      intro c mem
      exact rest _ _ (FiniteDomain.memLeft _ (FiniteDomain.memMap Prod.fst mem))
        (FiniteDomain.memRight _ (FiniteDomain.memMap Prod.snd mem))
  let ⟨f,yes⟩ := together
  exact ⟨fun i => (f i).val, fun i => (f i).property, fun i j => yes (i,j)⟩

end Fishbone

-- ports/Fishbone/PortSystem.lean
/- Simultaneous compatible choice with the extra successor condition. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P I : Type u} {G : Ladder I} {k : I} {O : Poset P} {n : Nat}
  {ports : I → Port P} {i j : I}

structure PortSystem (G : Ladder I) (O : Poset P) (k : I) (ports : I → Port P) : Prop where
  valid : ∀ i, G.lt i k → IsPort (G.size i) O (ports i)
  pairs : ∀ i j, G.lt i j → G.lt j k → Follows G O i j (ports i) (ports j)

theorem simultaneousPorts (width : WidthLE O n) (big : Fits (G.size k) P)
    (prior : ∀ i, G.lt i k → SolvedWidth n (G.size i)) :
    ∃ ports, PortSystem G O k ports := by
  let J := fun i => G.lt i k
  let D := fun i : Subtype J => IsPort (G.size i.val) O
  let R := fun i j : Subtype J => G.lt i.val j.val
  let F := fun i j : Subtype J => Follows G O i.val j.val
  have steps : Steps R D F := by
    constructor
    · intro i
      have many : Wide (G.size i.val) (fun _ : P => True) := by
        let ⟨f,sep⟩ := Fits.trans (G.weak i.property) big
        exact ⟨f,sep,fun _ => trivial⟩
      let ⟨p,h,_⟩ := firstPort width (G.infinite _) (fun _ _ _ h => h) many
      exact ⟨p,h⟩
    · intro i j ij q h
      exact predecessorPort width ij h (prior _ i.property) (prior _ j.property)
    · intro i j l ij jl x y z h b
      exact Follows.trans (G:=G) ij jl h b
  have ord : Ranks R := G.ranks.restrict J
  let ⟨f,ok,good⟩ := steps.compact ord (fun i => finitePorts width (G.infinite i.val))
  let blank : Port P := .inl (fun _ => False)
  let ⟨p,agree,_⟩ := splitMap J f (fun _ => blank)
  have eq (i : I) (hi : G.lt i k) : p i = f ⟨i,hi⟩ := agree ⟨i,hi⟩
  refine ⟨p,⟨?_,?_⟩⟩
  · intro i hi
    rw [eq i hi]
    exact ok _
  · intro i j ij jk
    rw [eq i (G.strict ij jk),eq j jk]
    exact good _ _ ij

theorem PortSystem.nest (sys : PortSystem G O k ports) (le : G.le i j)
    (jk : G.lt j k) : Compatible O (ports i) (ports j) := by
  cases G.cases le with
  | inl same => exact same ▸ Compatible.refl O (ports i)
  | inr lt => exact (sys.pairs i j lt jk).1

end Fishbone

-- fronts/Fishbone/FrontBase.lean
/- The first lost upper side cannot be a limit.
   A point on an earlier upper side that leaves the later upper
   side forces at least the earlier scale of points below it inside
   the later lower side. At a limit that contradicts smallness. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {I P : Type u} {G : Ladder I} {O : Poset P} {p : I → Port P}
  {a i j k l m : I} {x y z : P}

theorem Ladder.noLoop (G : Ladder I) (i : I) : ¬ G.lt i i :=
  fun no => no (G.refl _)

theorem Ladder.ltNe (G : Ladder I) (h : G.lt i j) : i ≠ j :=
  fun eq => G.noLoop j (eq ▸ h)

theorem Ladder.ltOrLe (G : Ladder I) (i j : I) : G.lt i j ∨ G.le j i := by
  by_cases h : G.lt i j
  · exact Or.inl h
  · exact Or.inr (G.notLess h)

theorem Ladder.above (G : Ladder I) (limit : ¬ G.Available k) (ak : G.lt a k)
    {U : P → Prop} (small : ¬ Wide (G.size k) U) :
    ∃ i, G.lt a i ∧ G.lt i k ∧ ¬ Wide (G.size i) U := by
  let ⟨b,bk,_,fit⟩ := G.room (S:=Subtype U) limit (fun w => small (Wide.iffFits.mpr w))
  have step : ∃ i, G.lt a i ∧ G.lt b i ∧ G.lt i k := by
    cases G.total a b with
    | inl ab =>
      let ⟨i,bi,_,ik⟩ := G.higher limit bk
      exact ⟨i,G.left ab bi,bi,ik⟩
    | inr ba =>
      let ⟨i,ai,_,ik⟩ := G.higher limit ak
      exact ⟨i,ai,G.left ba ai,ik⟩
  let ⟨i,ai,bi,ik⟩ := step
  exact ⟨i,ai,ik,fun w => bi ((Wide.iffFits.mp w).trans fit)⟩

theorem IsPort.badBelow {q : Port P} (h : IsPort (G.size i) O q) (no : ¬ Roof O q x) :
    ¬ Wide (G.size i) (fun y => Floor O q y ∧ O.le y x) := by
  intro big
  cases q with
  | inr T => exact h.2 (big.mono (fun _ hy => hy.1))
  | inl D =>
    apply no
    intro z hz
    apply Classical.byContradiction
    intro fail
    exact (h.2.2 z hz).2 (big.mono (fun y hy =>
      ⟨hy.1,fun zy => fail (O.trans zy hy.2)⟩))

theorem PortSystem.cross (sys : PortSystem G O k p)
    (ij : G.lt i j) (jk : G.lt j k) (tx : Roof O (p i) x) (no : ¬ Roof O (p j) x) :
    Wide (G.size i) (fun y => Floor O (p j) y ∧ O.le y x) := by
  have hi := sys.valid i (G.strict ij jk)
  have hj := sys.valid j jk
  have h := (sys.pairs _ _ ij jk).1
  cases hiEq : p i with
  | inl D =>
    have hd : IsPort (G.size i) O (.inl D) := hiEq ▸ hi
    have above : Upper O D x := show Roof O (.inl D) x from hiEq ▸ tx
    exact hd.1.large.mono (fun y hy => ⟨h.1 _ (hiEq.symm ▸ (show Floor O (.inl D) y from hy)),above _ hy⟩)
  | inr T =>
    have ht : IsPort (G.size i) O (.inr T) := hiEq ▸ hi
    have inside : T x := show Roof O (.inr T) x from hiEq ▸ tx
    cases h.2.2 _ hiEq with
    | inl eq => exact False.elim (no (eq ▸ tx))
    | inr hit =>
      let ⟨t,tt,dt⟩ := hit
      let ⟨u,tu,ux,ut⟩ := ht.1.pair inside tt
      exact (ht.1.filled tu).mono (fun y hy =>
        ⟨hj.initial _ _ (O.trans hy.2 ut) dt,O.trans hy.2 ux⟩)

def Active (G : Ladder I) (a k i : I) := G.le a i ∧ G.lt i k

def FirstLoss (G : Ladder I) (O : Poset P) (p : I → Port P) (a k : I) (x : P) (i : I) :=
  Active G a k i ∧ (¬ Roof O (p i) x) ∧ ∀ j, G.le a j → G.lt j i → Roof O (p j) x

theorem FirstLoss.available (loss : FirstLoss G O p a k x i)
    (sys : PortSystem G O k p) (start : G.Available a) : G.Available i := by
  apply Classical.byContradiction
  intro limit
  cases G.cases loss.1.1 with
  | inl eq => exact limit (eq ▸ start)
  | inr ai =>
    have small := (sys.valid i loss.1.2).badBelow loss.2.1
    let ⟨j,aj,ji,few⟩ := G.above limit ai small
    exact few (sys.cross ji loss.1.2 (loss.2.2 j (G.weak aj) ji) loss.2.1)

def Chamber (G : Ladder I) (O : Poset P) (p : I → Port P) (a i : I) (x : P) :=
  Floor O (p i) x ∧ ∀ j, G.le a j → G.lt j i → Roof O (p j) x

theorem Chamber.before (left : Chamber G O p a i x) (right : Chamber G O p a j y)
    (ai : G.le a i) (ij : G.lt i j) : O.le x y :=
  floorRoof O _ left.1 (right.2 i ai ij)

theorem Chamber.separated (left : Chamber G O p a i x) (right : Chamber G O p a j x)
    (sys : PortSystem G O k p) (ai : G.le a i) (jk : G.lt j k) (ij : G.lt i j) : False :=
  (sys.valid i (G.strict ij jk)).disjoint (G.infinite i) left.1 (right.2 i ai ij)

theorem initialChamber (G : Ladder I) (O : Poset P) (p : I → Port P) (a : I) :
    Chamber G O p a a = Floor O (p a) := by
  funext y
  exact propext ⟨fun h => h.1, fun h => ⟨h,fun _ ai ia => False.elim (ia ai)⟩⟩

theorem nextChamber (sys : PortSystem G O k p) (ai : G.le a i) (next : G.Next i j)
    (jk : G.lt j k) :
    Chamber G O p a j = (fun x => Roof O (p i) x ∧ Floor O (p j) x) := by
  funext y
  apply propext
  exact ⟨fun h => ⟨h.2 i ai next.1,h.1⟩,
    fun h => ⟨h.2,fun _ _ lj =>
      (sys.nest (G.previous next lj) (G.strict next.1 jk)).2.1 y h.1⟩⟩

end Fishbone

-- fronts/Fishbone/FrontSupply.lean
/- Eventual capture of every point, and a sharp capacity bound on
   each rectangle of unsuccessful cuts. Interpose a successor scale
   before taking a union that might otherwise be singular. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {I P : Type u} {G : Ladder I} {O : Poset P} {p : I → Port P}
  {a i j k l m : I} {x y z : P}

def NearTop (G : Ladder I) (k : I) (O : Poset P) :=
  ∀ x, ¬ Wide (G.size k) (fun y => ¬ O.le x y)

theorem IsPort.captures {q : Port P} (h : IsPort (G.size i) O q)
    (small : ¬ Wide (G.size i) (fun y => ¬ O.le x y)) : Floor O q x := by
  cases q with
  | inl D =>
    let ⟨y,dy,ok⟩ := (h.1.large.without (G.infinite i) small).inhabited (G.infinite i)
    exact h.1.down (Classical.byContradiction ok) dy
  | inr T =>
    intro y ty
    apply Classical.byContradiction
    intro no
    exact small ((h.1.filled ty).mono (fun z hz xz => no (O.trans xz hz.2)))

theorem PortSystem.covers (sys : PortSystem G O k p) (limit : ¬ G.Available k)
    (near : NearTop G k O) (ak : G.lt a k) (x : P) :
    ∃ i, Active G a k i ∧ Floor O (p i) x := by
  let ⟨i,ai,ik,few⟩ := G.above limit ak (near x)
  exact ⟨i,⟨G.weak ai,ik⟩,(sys.valid _ ik).captures few⟩

theorem PortSystem.nextRise (sys : PortSystem G O k p) (next : G.Next i j)
    (jk : G.lt j k) {D : P → Prop} (rise : p j = .inl D) :
    ∃ z, Roof O (p i) z ∧ D z := by
  have order := (sys.pairs _ _ next.1 jk).1
  have valid : IsPort (G.size j) O (.inl D) := rise ▸ sys.valid _ jk
  cases tag : p i with
  | inr T =>
    cases order.2.2 T tag with
    | inl eq => cases (tag.symm.trans (eq.trans rise))
    | inr hit =>
      let ⟨z,tz,dz⟩ := hit
      exact ⟨z,tz,show Floor O (.inl D) z from rise ▸ dz⟩
  | inl B =>
    have inc : ∀ x, B x → D x := by
      intro x hx
      have below : Floor O (p i) x := tag.symm ▸ (show Floor O (.inl B) x from hx)
      exact show Floor O (.inl D) x from rise ▸ order.1 x below
    have prev : IsPort (G.size i) O (.inl B) := tag ▸ sys.valid _ (G.strict next.1 jk)
    have few : ¬ Wide (G.size j) (Defects O D B) := by
      intro large
      apply next.1
      refine (Wide.iffFits.mp large).trans (defectsFit (G.infinite i) ?_ inc prev.2.1)
      intro x dx
      exact G.bound next _ (fun w => (valid.2.2 _ dx).2 (Wide.iffFits.mpr w))
    let ⟨z,dz,good⟩ := (valid.1.large.without (G.infinite j) few).inhabited (G.infinite j)
    exact ⟨z,fun x bx => Classical.byContradiction (fun no => good ⟨⟨x,bx⟩,dz,no⟩),dz⟩

theorem PortSystem.meetsRise (sys : PortSystem G O k p) (ij : G.lt i j)
    (jk : G.lt j k) {D : P → Prop} (rise : p j = .inl D) :
    ∃ z, Roof O (p i) z ∧ D z := by
  let ⟨h,next,hj⟩ := G.nextBelow ij
  have hk := G.left hj jk
  have order := sys.nest hj jk
  cases tag : p h with
  | inl B =>
    let ⟨z,tz,bz⟩ := sys.nextRise next hk tag
    have low : Floor O (p h) z := tag.symm ▸ (show Floor O (.inl B) z from bz)
    exact ⟨z,tz,show Floor O (.inl D) z from rise ▸ order.1 z low⟩
  | inr T =>
    cases order.2.2 T tag with
    | inl eq => cases (tag.symm.trans (eq.trans rise))
    | inr hit =>
      let ⟨z,tz,dz⟩ := hit
      have high : Roof O (p h) z := tag.symm ▸ (show Roof O (.inr T) z from tz)
      exact ⟨z,(sys.pairs _ _ next.1 hk).1.2.1 z high,
        show Floor O (.inl D) z from rise ▸ dz⟩

theorem PortSystem.upperSeed (sys : PortSystem G O k p) (limit : ¬ G.Available k)
    (ik : G.lt i k) : ∃ z, Roof O (p i) z := by
  let ⟨j,ij,_,jk⟩ := G.higher limit ik
  cases tag : p j with
  | inl D =>
    let ⟨z,tz,_⟩ := sys.meetsRise ij jk tag
    exact ⟨z,tz⟩
  | inr T =>
    have h : IsPort (G.size j) O (.inr T) := tag ▸ sys.valid _ jk
    let ⟨z,tz⟩ := h.1.nonempty
    exact ⟨z,(sys.pairs _ _ ij jk).1.2.1 z
      (tag.symm ▸ (show Roof O (.inr T) z from tz))⟩

theorem PortSystem.rectangle (sys : PortSystem G O k p) (ij : G.lt i j) (jk : G.lt j k) :
    ¬ Wide (G.size j) (fun x => Floor O (p j) x ∧ ¬ Roof O (p i) x) := by
  intro large
  have valid := sys.valid j jk
  cases tag : p j with
  | inl D =>
    let ⟨z,tz,dz⟩ := sys.meetsRise ij jk tag
    have h : IsPort (G.size j) O (.inl D) := tag ▸ valid
    exact (h.2.2 z dz).2 (large.mono (fun x hx =>
      ⟨show Floor O (.inl D) x from tag ▸ hx.1,fun zx =>
        hx.2 ((sys.valid _ (G.strict ij jk)).up zx tz)⟩))
  | inr T =>
    have h : IsPort (G.size j) O (.inr T) := tag ▸ valid
    exact h.2 (large.mono (fun x hx => show Floor O (.inr T) x from tag ▸ hx.1))

theorem PortSystem.topRectangle (sys : PortSystem G O k p) (limit : ¬ G.Available k)
    (near : NearTop G k O) (ik : G.lt i k) :
    ¬ Wide (G.size k) (fun x => ¬ Roof O (p i) x) := by
  let ⟨z,hz⟩ := sys.upperSeed limit ik
  intro large
  exact near z (large.mono (fun x hx zx => hx ((sys.valid i ik).up zx hz)))

end Fishbone

-- fronts/Fishbone/ChamberPlan.lean
/- Classify all nonchamber points and appoint them to failed cuts.
   Nothing is inserted at an unavailable scale. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {I P : Type u} {G : Ladder I} {O : Poset P} {p : I → Port P}
  {a i j k l m : I} {x y z : P}

def Kept (G : Ladder I) (O : Poset P) (p : I → Port P) (a k : I) (x : P) :=
  ∃ i, Active G a k i ∧ Chamber G O p a i x

def FirstEntry (G : Ladder I) (O : Poset P) (p : I → Port P) (a k : I) (x : P) (i : I) :=
  Active G a k i ∧ Floor O (p i) x ∧ ∀ j, G.le a j → G.lt j i → ¬ Floor O (p j) x

theorem PortSystem.events (sys : PortSystem G O k p) (limit : ¬ G.Available k)
    (near : NearTop G k O) (ak : G.lt a k) (x : P) :
    (∃ i, FirstLoss G O p a k x i) ∧ (∃ i, FirstEntry G O p a k x i) := by
  let ⟨d,⟨hd,dx⟩,first⟩ := firstWitness G.ranks.1
    (fun i => Active G a k i ∧ Floor O (p i) x) (sys.covers limit near ak x)
  have no : ¬ Roof O (p d) x := (sys.valid _ hd.2).disjoint (G.infinite d) dx
  let ⟨b,⟨hb,bx⟩,earliest⟩ := firstWitness G.ranks.1
    (fun i => Active G a k i ∧ ¬ Roof O (p i) x) ⟨d,hd,no⟩
  exact ⟨⟨b,hb,bx,fun i ai ib => Classical.byContradiction (fun lost =>
      earliest _ ib ⟨⟨ai,G.strict ib hb.2⟩,lost⟩)⟩,
    ⟨d,hd,dx,fun i ai id hit => first _ id ⟨⟨ai,G.strict id hd.2⟩,hit⟩⟩⟩

theorem missedStrict (sys : PortSystem G O k p) (loss : FirstLoss G O p a k x i)
    (entry : FirstEntry G O p a k x j) (lost : ¬ Kept G O p a k x) : G.lt i j := by
  intro ji
  cases G.cases ji with
  | inl same =>
    subst j
    exact lost ⟨i,loss.1,entry.2.1,loss.2.2⟩
  | inr lt =>
    exact (sys.valid j entry.1.2).disjoint (G.infinite j)
      entry.2.1 (loss.2.2 j entry.1.1 lt)

theorem FirstLoss.persists (loss : FirstLoss G O p a k x i)
    (sys : PortSystem G O k p) (ij : G.le i j) (jk : G.lt j k) : ¬ Roof O (p j) x :=
  fun high => loss.2.1 ((sys.nest ij jk).2.1 _ high)

structure ChamberPlan (G : Ladder I) (O : Poset P) (p : I → Port P)
    (a k : I) (s : P → I) : Prop where
  failed : ∀ x, ¬ Kept G O p a k x → Active G a k (s x) ∧ G.Available (s x) ∧
    (¬ Floor O (p (s x)) x) ∧ ¬ Roof O (p (s x)) x
  fits : ∀ i, Fits {x // ¬ Kept G O p a k x ∧ s x = i} (G.size i)

theorem PortSystem.arrange (sys : PortSystem G O k p) (limit : ¬ G.Available k)
    (near : NearTop G k O) (ak : G.lt a k) (start : G.Available a) :
    ∃ s, ChamberPlan G O p a k s := by
  let events := sys.events limit near ak
  let b := fun x => Classical.choose (events x).1
  let d := fun x => Classical.choose (events x).2
  have loss (x : P) : FirstLoss G O p a k x (b x) := Classical.choose_spec (events x).1
  have entry (x : P) : FirstEntry G O p a k x (d x) := Classical.choose_spec (events x).2
  let W := fun x => ¬ Kept G O p a k x
  have valid : Admitted G b d W k := fun x wx =>
    ⟨(loss x).available sys start,missedStrict sys (loss x) (entry x) wx,G.weak (entry x).1.2⟩
  have light : Light G b d W k := by
    intro i j ij jk many
    have ik := G.right ij jk
    cases G.cases jk with
    | inl eq =>
      subst j
      exact sys.topRectangle limit near ik (many.mono (fun x h =>
        (loss x).persists sys h.2.2 ik))
    | inr lt =>
      exact sys.rectangle ij lt (many.mono (fun x h =>
        ⟨(sys.nest h.2.1 lt).1 x (entry x).2.1,(loss x).persists sys h.2.2 ik⟩))
  let ⟨s,plan⟩ := appointment valid light
  refine ⟨s,⟨?_,plan.capacity⟩⟩
  intro x wx
  let ⟨active,bs,sd⟩ := plan.valid x wx
  have asx := G.trans (loss x).1.1 bs
  have sk := G.strict sd (entry x).1.2
  exact ⟨⟨asx,sk⟩,active,(entry x).2.2 _ asx sd,(loss x).persists sys bs sk⟩

end Fishbone

-- fronts/Fishbone/FrontEnds.lean
/- A falling port exits at a successor. An available rising port
   has a full chamber. No continuity assumption is used for either. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {I P : Type u} {G : Ladder I} {O : Poset P} {p : I → Port P}
  {a i j k l m : I} {x y z : P}

theorem Ladder.predecessor (G : Ladder I) (aj : G.lt a j) (avail : G.Available j) :
    ∃ i, G.le a i ∧ G.Next i j := by
  cases avail with
  | inl few => exact False.elim (aj (few.trans (G.infinite a)))
  | inr hit =>
    let ⟨i,next⟩ := hit
    exact ⟨i,G.previous next aj,next⟩

theorem Ladder.previousEq (G : Ladder I) (a : G.Next i j) (b : G.Next l j) : i = l :=
  G.antisym (G.previous b a.1) (G.previous a b.1)

theorem Ladder.nextEq (G : Ladder I) (a : G.Next i j) (b : G.Next i l) : j = l :=
  G.antisym (a.2 _ b.1) (b.2 _ a.1)

theorem PortSystem.earlierFall (sys : PortSystem G O k p) (mi : G.le m i)
    (ik : G.lt i k) {T : P → Prop} (fall : p m = .inr T)
    (free : ¬ ∃ t, T t ∧ Floor O (p i) t) : p i = .inr T := by
  cases (sys.nest mi ik).2.2 T fall with
  | inl eq => exact eq.symm.trans fall
  | inr hit => exact False.elim (free hit)

theorem PortSystem.fallExit (sys : PortSystem G O k p) (limit : ¬ G.Available k)
    (near : NearTop G k O) (mk : G.lt m k) {T : P → Prop} (fall : p m = .inr T) :
    ∃ i j, G.le m i ∧ G.Next i j ∧ G.lt j k ∧ p i = .inr T ∧ p i ≠ p j := by
  let hits := fun j => Active G m k j ∧ ∃ t, T t ∧ Floor O (p j) t
  have atM : IsPort (G.size m) O (.inr T) := fall ▸ sys.valid m mk
  have some : ∃ j, hits j := by
    let ⟨t,tt⟩ := atM.1.nonempty
    let ⟨j,act,tj⟩ := sys.covers limit near mk t
    exact ⟨j,act,t,tt,tj⟩
  let ⟨j,⟨act,t,tt,tj⟩,first⟩ := firstWitness G.ranks.1 hits some
  have atJ := sys.valid j act.2
  have diff : p j ≠ .inr T := fun eq => atJ.disjoint (G.infinite j) tj
    (eq.symm ▸ (show Roof O (.inr T) t from tt))
  have mj : G.lt m j := fun jm => diff ((G.antisym jm act.1) ▸ fall)
  have still (i : I) (mi : G.le m i) (ij : G.lt i j) : p i = .inr T := by
    have ik := G.strict ij act.2
    exact sys.earlierFall mi ik fall (fun hit => first i ij ⟨⟨mi,ik⟩,hit⟩)
  have avail : G.Available j := by
    apply Classical.byContradiction
    intro none
    let ⟨i,mi,ij,few⟩ := G.above none mj (atJ.sparse tj)
    have h : IsPort (G.size i) O (.inr T) := (still i (G.weak mi) ij) ▸
      sys.valid i (G.strict ij act.2)
    exact few ((h.1.filled tt).mono (fun _ hx => hx.2))
  let ⟨i,mi,next⟩ := G.predecessor mj avail
  have same := still i mi next.1
  exact ⟨i,j,mi,next,act.2,same,fun eq => diff (eq.symm.trans same)⟩

theorem PortSystem.fullRise (sys : PortSystem G O k p) (act : Active G a k j)
    (avail : G.Available j) {D : P → Prop} (rise : p j = .inl D) :
    Wide (G.size j) (Chamber G O p a j) := by
  have h : IsPort (G.size j) O (.inl D) := rise ▸ sys.valid j act.2
  cases G.cases act.1 with
  | inl eq =>
    subst a
    rw [initialChamber,rise]
    exact h.1.large
  | inr aj =>
    let ⟨i,ai,next⟩ := G.predecessor aj avail
    let ⟨z,tz,dz⟩ := sys.nextRise next act.2 rise
    rw [nextChamber sys ai next act.2]
    apply (h.1.large.without (G.infinite j) (h.2.2 z dz).2).mono
    intro y hy
    have zy : O.le z y := Classical.byContradiction (fun no => hy.2 ⟨hy.1,no⟩)
    exact ⟨(sys.valid i (G.strict next.1 act.2)).up zy tz,
      rise.symm ▸ (show Floor O (.inl D) y from hy.1)⟩

theorem PortSystem.riseExclusions (sys : PortSystem G O k p) (jk : G.lt j k)
    {D : P → Prop} (rise : p j = .inl D) (dz : D z) :
    ¬ Wide (G.size j) (fun y => Chamber G O p a j y ∧ ¬ O.le z y) := by
  have h : IsPort (G.size j) O (.inl D) := rise ▸ sys.valid j jk
  exact fun many => (h.2.2 z dz).2 (many.mono (fun y hy =>
    ⟨show Floor O (.inl D) y from rise ▸ hy.1.1,hy.2⟩))

theorem PortSystem.chamberFit (sys : PortSystem G O k p) (a : I) (jk : G.lt j k) :
    Fits (Subtype (Chamber G O p a j)) (G.size j) :=
  (Fits.subset (fun _ h => h.1)).trans (sys.valid _ jk).fits

theorem PortSystem.anchor (sys : PortSystem G O k p) (ik : G.lt i k)
    (least : ∀ y, O.le x y) : Floor O (p i) x := by
  apply (sys.valid _ ik).captures
  intro many
  let ⟨y,bad⟩ := many.inhabited (G.infinite i)
  exact bad (least y)

end Fishbone

-- fronts/Fishbone/PanelRows.lean
/- Whole rows versus bad points; pasting mutually separated strata. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {I P : Type u} {G : Ladder I} {O : Poset P} {p : I → Port P}
  {a i j k l m : I} {x y z : P}

variable {J V U B : P → Prop} {r : P → P} {n : Nat} {L : Type u}

theorem Panel.plenty (rep : Panel O J r) (width : WidthLE O n) (inf : Fits Nat L)
    (many : Wide L U) (inc : ∀ x, U x → J x) (few : ¬ Wide L B)
    (rule : ∀ x y, U x → J y → r x = r y → ¬ V y → B y) :
    Wide L (Gallery J r V) := by
  let ⟨f,paint⟩ := width.colors
  let ⟨c,large⟩ := many.someColor inf f (finListing n)
  let ⟨g,sep,into⟩ := large
  have marked (d : L) : J (g d) := inc _ (into d).1
  have inj : Separates (fun d => r (g d)) := by
    intro d e eq
    apply sep
    cases paint _ _ ((into d).2.trans (into e).2.symm) with
    | inl le => exact rep.anti _ _ (marked d) (marked e) eq le
    | inr le => exact (rep.anti _ _ (marked e) (marked d) eq.symm le).symm
  let rows := fun z => ∃ d, r (g d) = z
  let bad := fun z => ∃ y, B y ∧ r y = z
  have hits : Wide L rows := ⟨fun d => r (g d),inj,fun d => ⟨d,rfl⟩⟩
  have rare : ¬ Wide L bad := by
    intro wide
    have small : Fits (Subtype bad) (Subtype B) := by
      apply Fits.covered (fun y : Subtype B => r y.val)
      intro z hz
      let ⟨y,hy,eq⟩ := hz
      exact ⟨⟨y,hy⟩,eq⟩
    exact few (Wide.iffFits.mpr ((Wide.iffFits.mp wide).trans small))
  apply (hits.without inf rare).mono
  intro z hz
  let ⟨d,eq⟩ := hz.1
  subst z
  refine ⟨rep.stays _ (marked d),rep.idem _ (marked d),?_⟩
  intro y jy ey
  exact Classical.byContradiction (fun no => hz.2 ⟨y,rule _ _ (into d).1 jy ey.symm no,ey⟩)

def Layered (O : Poset P) (good : I → Prop) (piece : I → P → Prop) :=
  ∀ i j x y, good i → good j → i ≠ j → piece i x → piece j y →
    x ≠ y ∧ (O.le x y ∨ O.le y x)

def RegionOf (good : I → Prop) (piece : I → P → Prop) (x : P) :=
  ∃ i, good i ∧ piece i x

theorem Layered.divided {good : I → Prop} {piece : I → P → Prop}
    (apart : Layered O good piece) (hi : good i) :
    Divided O (piece i) (RegionOf good piece) := by
  intro x y sx uy no
  let ⟨j,hj,sy⟩ := uy
  exact (apart i j x y hi hj (fun eq => no (eq.symm ▸ sy)) sx sy).2

theorem Layered.assemble {good : I → Prop} {piece : I → P → Prop}
    (apart : Layered O good piece) {rows : I → (P → P) → Prop}
    (each : ∀ i, good i → ∃ r, Panel O (piece i) r ∧ rows i r) :
    ∃ s, Panel O (RegionOf good piece) s ∧
      ∀ i, good i → ∃ r, Panel O (piece i) r ∧ rows i r ∧ ∀ x, piece i x → s x = r x := by
  have choice : ∀ i, ∃ r : P → P, good i → Panel O (piece i) r ∧ rows i r := by
    intro i
    by_cases yes : good i
    · let ⟨r,h⟩ := each i yes
      exact ⟨r,fun _ => h⟩
    · exact ⟨fun x => x,fun h => False.elim (yes h)⟩
  let r := fun i => Classical.choose (choice i)
  have sound (i : I) (hi : good i) : Panel O (piece i) (r i) ∧ rows i (r i) :=
    Classical.choose_spec (choice i) hi
  have pick (x : P) : ∃ y, ∀ i, good i → piece i x → y = r i x := by
    by_cases hit : RegionOf good piece x
    · let ⟨j,hj,sx⟩ := hit
      refine ⟨r j x,?_⟩
      intro i hi px
      have eq : j = i :=
        Classical.byContradiction (fun ne => (apart j i x x hj hi ne sx px).1 rfl)
      exact eq ▸ rfl
    · exact ⟨x,fun i hi px => False.elim (hit ⟨i,hi,px⟩)⟩
  let s := fun x => Classical.choose (pick x)
  have matchAt (i : I) (hi : good i) (x : P) (px : piece i x) : s x = r i x :=
    Classical.choose_spec (pick x) i hi px
  refine ⟨s,⟨?_,?_,?_,?_⟩,fun i hi => ⟨_,(sound i hi).1,(sound i hi).2,matchAt i hi⟩⟩
  · intro x hx
    let ⟨i,hi,px⟩ := hx
    exact ⟨i,hi,(matchAt i hi x px).symm ▸ (sound _ hi).1.stays x px⟩
  · intro x hx
    let ⟨i,hi,px⟩ := hx
    rw [matchAt i hi x px,matchAt i hi _ ((sound i hi).1.stays _ px)]
    exact (sound _ hi).1.idem x px
  · intro x y hx hy
    let ⟨i,hi,px⟩ := hx
    let ⟨j,hj,py⟩ := hy
    rw [matchAt i hi x px, matchAt j hj y py]
    by_cases eq : i = j
    · subst j
      exact (sound _ hi).1.chain _ _ px py
    · exact (apart i j _ _ hi hj eq ((sound _ hi).1.stays _ px) ((sound _ hj).1.stays _ py)).2
  · intro x y hx hy eq le
    let ⟨i,hi,px⟩ := hx
    let ⟨j,hj,py⟩ := hy
    have tie := (matchAt i hi x px).symm.trans (eq.trans (matchAt j hj y py))
    by_cases same : i = j
    · subst j
      exact (sound _ hi).1.anti _ _ px py tie le
    · exact False.elim ((apart i j _ _ hi hj same ((sound _ hi).1.stays _ px)
        ((sound _ hj).1.stays _ py)).1 tie)

end Fishbone

-- fronts/Fishbone/Slabs.lean
/- Assemble all noninitial chambers of one wing, including the special
   successor partitions. Both supplies use whole rows of the one panel. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {I P : Type u} {G : Ladder I} {O : Poset P} {p : I → Port P}
  {a i j k l m : I} {x y z : P}

variable {n : Nat}

def Later (G : Ladder I) (a k j : I) := G.lt a j ∧ G.lt j k

def Outer (G : Ladder I) (O : Poset P) (p : I → Port P) (a k : I) :=
  RegionOf (Later G a k) (Chamber G O p a)

def Transition (G : Ladder I) (p : I → Port P) (a i j : I) (T : P → Prop) :=
  G.le a i ∧ G.Next i j ∧ p i = .inr T ∧ p i ≠ p j

def RichFall (G : Ladder I) (O : Poset P) (p : I → Port P) (a j : I) (r : P → P) :=
  ∀ i T, Transition G p a i j T → ∀ t, T t →
    Wide (G.size i) (Gallery (Chamber G O p a j) r (fun y => O.le y t))

theorem PortSystem.layered (sys : PortSystem G O k p) (a : I) :
    Layered O (Later G a k) (Chamber G O p a) := by
  intro i j x y hi hj ne px py
  cases G.ranks.2 i j ne with
  | inl ij =>
    exact ⟨fun eq => Chamber.separated px (eq.symm ▸ py) sys (G.weak hi.1) hj.2 ij,
      Or.inl (px.before py (G.weak hi.1) ij)⟩
  | inr ji =>
    exact ⟨fun eq => Chamber.separated py (eq ▸ px) sys (G.weak hj.1) hi.2 ji,
      Or.inr (py.before px (G.weak hj.1) ji)⟩

theorem PortSystem.oneSlab (sys : PortSystem G O k p) (width : WidthLE O n)
    (prior : ∀ i, G.lt i k → SolvedWidth n (G.size i)) (hj : Later G a k j) :
    ∃ r, Panel O (Chamber G O p a j) r ∧ RichFall G O p a j r := by
  by_cases hit : ∃ i T, Transition G p a i j T
  · let ⟨i,T,h⟩ := hit
    let ⟨ai,next,tag,ne⟩ := h
    have agree : Chamber G O p a j = (fun y => T y ∧ Floor O (p j) y) := by
      rw [nextChamber sys ai next hj.2,tag]
      rfl
    let ⟨r,rep,supply⟩ := (sys.pairs i j next.1 hj.2).2 next T tag ne
    refine ⟨r,agree.symm ▸ rep,?_⟩
    intro l U h
    have same := G.previousEq next h.2.1
    subst l
    have eq : T = U := Sum.inr.inj (tag.symm.trans h.2.2.1)
    subst U
    rw [agree]
    exact supply
  · let ⟨r,h⟩ := (prior j hj.2).panel width (sys.chamberFit a hj.2)
    exact ⟨r,h,fun i T tr => False.elim (hit ⟨i,T,tr⟩)⟩

structure OuterRows (G : Ladder I) (O : Poset P) (p : I → Port P) (a k : I) (r : P → P) :
    Prop where
  panel : Panel O (Outer G O p a k) r
  rise : ∀ j, Later G a k j → G.Available j → ∀ D, p j = .inl D → ∀ z, D z →
    Wide (G.size j) (Gallery (Outer G O p a k) r (fun y => Chamber G O p a j y ∧ O.le z y))
  fall : ∀ i j T, G.lt j k → Transition G p a i j T → ∀ t, T t →
    Wide (G.size i) (Gallery (Outer G O p a k) r (fun y => Chamber G O p a j y ∧ O.le y t))

theorem PortSystem.slabs (sys : PortSystem G O k p) (width : WidthLE O n)
    (prior : ∀ i, G.lt i k → SolvedWidth n (G.size i)) (a : I) :
    ∃ r, OuterRows G O p a k r := by
  let apart := sys.layered a
  let ⟨s,rep,each⟩ := apart.assemble (rows:=RichFall G O p a)
    (fun j hj => sys.oneSlab width prior hj)
  have lift (j : I) (hj : Later G a k j) (V : P → Prop) (l : I)
      {r : P → P} (agree : ∀ x, Chamber G O p a j x → s x = r x)
      (big : Wide (G.size l) (Gallery (Chamber G O p a j) r V)) :
      Wide (G.size l) (Gallery (Outer G O p a k) s (fun y => Chamber G O p a j y ∧ V y)) := by
    apply big.mono
    intro c row
    have strong : Gallery (Chamber G O p a j) r (fun y => Chamber G O p a j y ∧ V y) c :=
      ⟨row.1,row.2.1,fun y hy eq => ⟨hy,row.2.2 y hy eq⟩⟩
    exact strong.extend rep (fun _ h => ⟨j,hj,h⟩) agree (apart.divided hj)
  refine ⟨s,⟨rep,?_,?_⟩⟩
  · intro j hj avail D rise z dz
    let ⟨r,h,_,agree⟩ := each j hj
    apply lift _ hj _ j agree
    exact h.plenty width (G.infinite j) (sys.fullRise ⟨G.weak hj.1,hj.2⟩ avail rise)
      (fun _ hx => hx) (sys.riseExclusions (a:=a) hj.2 rise dz)
      (fun _ _ _ hy _ bad => ⟨hy,bad⟩)
  · intro i j T jk tr t ht
    have hj : Later G a k j := ⟨G.left tr.1 tr.2.1.1,jk⟩
    let ⟨r,_,supply,agree⟩ := each j hj
    exact lift _ hj _ i agree (supply _ _ tr t ht)

theorem Outer.later (out : Outer G O p a k x) :
    Roof O (p a) x := by
  let ⟨_,hj,hx⟩ := out
  exact hx.2 a (G.refl _) hj.1

theorem Kept.classify (keep : Kept G O p a k x) :
    Floor O (p a) x ∨ Outer G O p a k x := by
  let ⟨j,hj,c⟩ := keep
  cases G.cases hj.1 with
  | inl eq => exact Or.inl (eq.symm ▸ c.1)
  | inr aj => exact Or.inr ⟨j,⟨aj,hj.2⟩,c⟩

end Fishbone

-- fronts/Fishbone/LayerAllocation.lean
/- Two-tier allocation in each layer. The early requests need a
   potentially smaller scale; late requests can avoid their images.
   Then make independent choices at disjoint layers. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {X C L I : Type u} {A B : X → Prop} {ok : X → C → Prop}

def DistinctOn (A : X → Prop) (e : X → C) := ∀ x y, A x → A y → e x = e y → x = y

def Service (A : X → Prop) (ok : X → C → Prop) :=
  ∃ e : X → C, DistinctOn A e ∧ ∀ x, A x → ok x (e x)

theorem serviceAt (seed : C) (fit : Fits (Subtype A) L) (enough : ∀ x, A x → Wide L (ok x)) :
    Service A ok := by
  let ⟨q,sep,hit⟩ := chooseScaled (fun x : Subtype A => ok x.val) fit
    (fun x => enough x.val x.property)
  let ⟨e,inside,_⟩ := splitMap A q (fun _ => seed)
  refine ⟨e,?_,?_⟩
  · intro x y hx hy eq
    exact congrArg Subtype.val (sep ⟨x,hx⟩ ⟨y,hy⟩
      ((inside ⟨x,hx⟩).symm.trans (eq.trans (inside ⟨y,hy⟩))))
  · intro x hx
    have eq : e x = q ⟨x,hx⟩ := inside ⟨x,hx⟩
    rw [eq]
    exact hit ⟨x,hx⟩

theorem serviceBoth (seed : C) (inf : Fits Nat L)
    (early : Service A ok) (few : ¬ Fits L (Subtype A))
    (late : Fits (Subtype B) L) (enough : ∀ x, B x → Wide L (ok x)) :
    Service (fun x => A x ∨ B x) ok := by
  let ⟨e,sep,valid⟩ := early
  let used := fun c => ∃ x, A x ∧ e x = c
  have small : ¬ Wide L used := by
    intro many
    apply few
    apply (Wide.iffFits.mp many).trans
    apply Fits.covered (fun x : Subtype A => e x.val)
    intro c h
    let ⟨x,hx,eq⟩ := h
    exact ⟨⟨x,hx⟩,eq⟩
  let ⟨g,diff,fresh⟩ := serviceAt (ok:=fun x c => ok x c ∧ ¬ used c) seed late
    (fun x hx => (enough x hx).without inf small)
  let ⟨f,l,r⟩ := splitMap A (fun x => e x.val) (fun x => g x.val)
  have yes (x : X) (hx : A x) : f x = e x := l ⟨x,hx⟩
  have no (x : X) (hx : ¬ A x) : f x = g x := r ⟨x,hx⟩
  have rest (x : X) (h : A x ∨ B x) (nx : ¬ A x) : B x :=
    Or.elim h (fun hx => False.elim (nx hx)) (fun k => k)
  refine ⟨f,?_,?_⟩
  · intro x y hx hy eq
    by_cases ax : A x
    · by_cases ay : A y
      · exact sep x y ax ay ((yes x ax).symm.trans (eq.trans (yes y ay)))
      · exact False.elim ((fresh y (rest y hy ay)).2
          ⟨x,ax,(yes x ax).symm.trans (eq.trans (no y ay))⟩)
    · by_cases ay : A y
      · exact False.elim ((fresh x (rest x hx ax)).2
          ⟨y,ay,(yes y ay).symm.trans (eq.symm.trans (no x ax))⟩)
      · exact diff x y (rest x hx ax) (rest y hy ay) ((no x ax).symm.trans (eq.trans (no y ay)))
  · intro x hx
    by_cases ax : A x
    · rw [yes x ax]
      exact valid x ax
    · rw [no x ax]
      exact (fresh x (rest x hx ax)).1

theorem serviceLayers {useAt : I → X → Prop} {location : I → C → Prop}
    (cover : ∀ x, ∃ i, useAt i x)
    (apart : ∀ i j c, location i c → location j c → i = j)
    (each : ∀ i, Service (useAt i) (fun x c => location i c ∧ ok x c)) :
    ∃ e : X → C, Separates e ∧ ∀ x, ok x (e x) := by
  let atX := fun x => Classical.choose (cover x)
  have job (x : X) : useAt (atX x) x := Classical.choose_spec (cover x)
  let f := fun i => Classical.choose (each i)
  have sound (i : I) : DistinctOn (useAt i) (f i) ∧
      ∀ x, useAt i x → location i (f i x) ∧ ok x (f i x) :=
    Classical.choose_spec (each i)
  refine ⟨fun x => f (atX x) x,?_,fun x => ((sound _).2 x (job x)).2⟩
  intro x y eq
  have loc (x : X) := ((sound _).2 x (job x)).1
  have same : f (atX x) x = f (atX y) y := eq
  have tie := apart _ _ _ (loc x) (same.symm ▸ loc y)
  exact (sound (atX x)).1 x y (job x) (tie.symm ▸ job y)
    (eq.trans (congrArg (fun i => f i y) tie.symm))

theorem Ladder.through {G : Ladder I} {s : X → I}
    (fit : ∀ i, Fits {x // s x = i} (G.size i)) (h : I) :
    Fits {x // G.le (s x) h} (G.size h) := by
  let J := fun i => G.lt i h
  let sets := fun i : Subtype J => fun x => s x = i.val
  have bound := unionBound (G.infinite h) (G.index h) sets
    (fun i => (fit i.val).trans (G.weak i.property))
  apply Fits.cover (G.infinite h) (fit h) bound
  intro x hx
  cases G.cases hx with
  | inl eq => exact Or.inl eq
  | inr lt => exact Or.inr ⟨⟨s x,lt⟩,rfl⟩

end Fishbone

-- fronts/Fishbone/Routing.lean
/- Route a failed cut either to its own rising chamber or to the
   first chamber strictly after its falling filter ends. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {I P : Type u} {G : Ladder I} {O : Poset P} {p : I → Port P}
  {a i j k l m : I} {x y z : P}

variable {X C : Type u} {s : X → I} {loc : I → C → Prop} {ok : X → C → Prop}

def FirstTier (G : Ladder I) (p : I → Port P) (a k : I) (s : X → I) (j : I) (x : X) :=
  ∃ i T, G.lt j k ∧ Transition G p a i j T ∧ G.le (s x) i ∧ p (s x) = .inr T

def SecondTier (p : I → Port P) (s : X → I) (j : I) (x : X) :=
  s x = j ∧ ∃ D, p j = .inl D

structure Routing (G : Ladder I) (p : I → Port P) (a k : I) (s : X → I)
    (loc : I → C → Prop) (ok : X → C → Prop) : Prop where
  active : ∀ x, Active G a k (s x) ∧ G.Available (s x)
  capacity : ∀ i, Fits {x // s x = i} (G.size i)
  disjoint : ∀ i j c, loc i c → loc j c → i = j
  fall : ∀ x i j T, G.lt j k → Transition G p a i j T → G.le (s x) i → p (s x) = .inr T →
    Wide (G.size i) (fun c => loc j c ∧ ok x c)
  rise : ∀ x D, p (s x) = .inl D → Wide (G.size (s x)) (fun c => loc (s x) c ∧ ok x c)

theorem Routing.cover (route : Routing G p a k s loc ok) (sys : PortSystem G O k p)
    (limit : ¬ G.Available k) (near : NearTop G k O) (x : X) :
    ∃ j, FirstTier G p a k s j x ∨ SecondTier p s j x := by
  cases tag : p (s x) with
  | inl D => exact ⟨s x,Or.inr ⟨rfl,D,tag⟩⟩
  | inr T =>
    let ⟨i,j,si,next,jk,fall,diff⟩ := sys.fallExit limit near (route.active x).1.2 tag
    exact ⟨j,Or.inl ⟨i,T,jk,⟨G.trans (route.active x).1.1 si,next,fall,diff⟩,si,tag⟩⟩

theorem Routing.early (route : Routing G p a k s loc ok) (j : I) (seed : C) :
    Service (FirstTier G p a k s j) (fun x c => loc j c ∧ ok x c) ∧
    ¬ Fits (G.size j) (Subtype (FirstTier G p a k s j)) := by
  let A := FirstTier G p a k s j
  by_cases hit : ∃ x, A x
  · let ⟨_,i,_,_,tr,_,_⟩ := hit
    have cap : Fits (Subtype A) (G.size i) := by
      apply Fits.trans _ (Ladder.through route.capacity i)
      apply Fits.subset
      intro y hy
      let ⟨l,_,_,t,sl,_⟩ := hy
      exact G.previousEq t.2.1 tr.2.1 ▸ sl
    refine ⟨serviceAt seed cap ?_,fun many => tr.2.1.1 (many.trans cap)⟩
    intro y hy
    let ⟨l,U,jk,t,sl,fall⟩ := hy
    exact G.previousEq t.2.1 tr.2.1 ▸ route.fall y l j U jk t sl fall
  · have none : ∀ x, ¬ A x := fun x h => hit ⟨x,h⟩
    refine ⟨⟨fun _ => seed,fun x _ h => False.elim (none x h),fun x h => False.elim (none x h)⟩,?_⟩
    intro large
    let ⟨x,hx⟩ := (Wide.iffFits.mpr large).inhabited (G.infinite j)
    exact none x hx

theorem Routing.assign (route : Routing G p a k s loc ok) (sys : PortSystem G O k p)
    (limit : ¬ G.Available k) (near : NearTop G k O) (seed : C) :
    ∃ e : X → C, Separates e ∧ ∀ x, ok x (e x) := by
  apply serviceLayers (useAt := fun j x => FirstTier G p a k s j x ∨ SecondTier p s j x)
    (route.cover sys limit near) route.disjoint
  intro j
  let ⟨first,few⟩ := route.early j seed
  have fits : Fits (Subtype (SecondTier p s j)) (G.size j) :=
    (Fits.subset (fun _ h => h.1)).trans (route.capacity j)
  apply serviceBoth seed (G.infinite j) first few fits
  intro x hx
  let ⟨eq,D,rise⟩ := hx
  subst j
  exact route.rise x D rise

end Fishbone

-- wings/Fishbone/Ambient.lean
/- Transport rows and cardinal bounds through an induced suborder.
   All local row labels become actual points of the ambient order. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P I : Type u} {G : Ladder I} {O : Poset P} {b : P} {a i j k : I}
  {B J K X H : P → Prop} {r s : P → P} {L : Type u} {n : Nat}

def Lifted {H : P → Prop} (A : Subtype H → Prop) (x : P) := ∃ hx : H x, A ⟨x,hx⟩

variable {A V : Subtype H → Prop} {t : Subtype H → Subtype H}

theorem Lifted.localize {x : P} (h : Lifted A x) (hx : H x) : A ⟨x,hx⟩ := by
  let ⟨_,yes⟩ := h
  exact yes

theorem Lifted.source {x : P} (h : Lifted A x) : H x := by
  let ⟨hx,_⟩ := h
  exact hx

theorem Lifted.fromPoint {x : Subtype H} (h : A x) : Lifted A x.val :=
  ⟨x.property,h⟩

theorem Wide.lifted (big : Wide L A) : Wide L (Lifted A) := by
  let ⟨f,sep,into⟩ := big
  exact ⟨fun i => (f i).val, fun i j eq => sep _ _ (subEq eq), fun i => Lifted.fromPoint (into i)⟩

theorem Wide.localize (big : Wide L (Lifted A)) : Wide L A :=
  (big.pullInside (fun _ h => h.source)).mono (fun y hy => hy.localize y.property)

theorem Fits.lifted (fit : Fits (Subtype A) L) : Fits (Subtype (Lifted A)) L := by
  apply Fits.trans _ fit
  apply Fits.covered (fun x : Subtype A => x.val.val)
  intro x hx
  let ⟨h,ax⟩ := hx
  exact ⟨⟨⟨x,h⟩,ax⟩,rfl⟩

theorem Panel.ambient (panel : Panel (O.induced H) A t) :
    ∃ r, Panel O (Lifted A) r ∧ ∀ x : Subtype H, r x.val = (t x).val := by
  let ⟨r,agree,_⟩ := splitMap H (fun y => (t y).val) (fun y => y.val)
  have eq (x : P) (hx : H x) : r x = (t ⟨x,hx⟩).val := agree ⟨x,hx⟩
  refine ⟨r,⟨?_,?_,?_,?_⟩,agree⟩
  · intro x hx
    let ⟨h,ax⟩ := hx
    rw [eq _ h]
    exact Lifted.fromPoint (panel.stays _ ax)
  · intro x hx
    let ⟨h,ax⟩ := hx
    rw [eq _ h]
    exact (agree _).trans (congrArg Subtype.val (panel.idem _ ax))
  · intro x y hx hy
    let ⟨h,ax⟩ := hx
    let ⟨g,ay⟩ := hy
    rw [eq _ h,eq _ g]
    exact panel.chain _ _ ax ay
  · intro x y hx hy same le
    let ⟨h,ax⟩ := hx
    let ⟨g,ay⟩ := hy
    exact congrArg Subtype.val (panel.anti _ _ ax ay
      (subEq ((eq _ h).symm.trans (same.trans (eq _ g)))) le)

theorem Gallery.ambient {c : Subtype H} (row : Gallery A t V c)
    (agree : ∀ x : Subtype H, r x.val = (t x).val) : Gallery (Lifted A) r (Lifted V) c.val := by
  refine ⟨Lifted.fromPoint row.1,(agree c).trans (congrArg Subtype.val row.2.1),?_⟩
  intro x hx eq
  let ⟨h,ax⟩ := hx
  exact ⟨h,row.2.2 ⟨x,h⟩ ax (subEq ((agree ⟨x,h⟩).symm.trans eq))⟩

theorem Wide.ambient (many : Wide L (Gallery A t V))
    (agree : ∀ x : Subtype H, r x.val = (t x).val) : Wide L (Gallery (Lifted A) r (Lifted V)) := by
  let ⟨f,sep,into⟩ := many
  exact ⟨fun i => (f i).val,fun i j eq => sep _ _ (subEq eq),fun i => (into i).ambient agree⟩

end Fishbone

-- wings/Fishbone/PanelExtension.lean
/- Join a new block above the fixed points of the base, not necessarily
   above every inserted point. A partial row assignment can then be
   extended with distinct eligible rows and no new fixed point. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P I : Type u} {G : Ladder I} {O : Poset P} {b : P} {a i j k : I}
  {B J K X H : P → Prop} {r s : P → P} {L : Type u} {n : Nat}

theorem Panel.joinAbove (base : Panel O B r) (next : Panel O J s)
    (apart : ∀ x, B x → J x → False)
    (above : ∀ x y, B x → Fixed r x → J y → O.le x y) :
    ∃ f, Panel O (fun x => B x ∨ J x) f ∧
      (∀ x, B x → f x = r x) ∧ (∀ x, J x → f x = s x) := by
  let ⟨f,l,t⟩ := splitMap B (fun x => r x.val) (fun x => s x.val)
  have left (x : P) (bx : B x) : f x = r x := l ⟨x,bx⟩
  have right (x : P) (jx : J x) : f x = s x := t ⟨x,fun h => apart x h jx⟩
  have distinct (x y : P) (bx : B x) (jy : J y) (eq : f x = f y) : False := by
    have same := (left x bx).symm.trans (eq.trans (right y jy))
    exact apart _ (base.stays _ bx) (same.symm ▸ next.stays _ jy)
  refine ⟨f,⟨?_,?_,?_,?_⟩,left,right⟩
  · intro x hx
    cases hx with
    | inl h => exact Or.inl ((left _ h).symm ▸ base.stays _ h)
    | inr h => exact Or.inr ((right _ h).symm ▸ next.stays _ h)
  · intro x hx
    cases hx with
    | inl h =>
      rw [left _ h,left _ (base.stays _ h)]
      exact base.idem _ h
    | inr h =>
      rw [right _ h,right _ (next.stays _ h)]
      exact next.idem _ h
  · intro x y hx hy
    cases hx with
    | inl bx =>
      rw [left x bx]
      cases hy with
      | inl by' =>
        rw [left y by']
        exact base.chain _ _ bx by'
      | inr jy =>
        rw [right y jy]
        exact Or.inl (above _ _ (base.stays _ bx) (base.idem _ bx) (next.stays _ jy))
    | inr jx =>
      rw [right x jx]
      cases hy with
      | inl by' =>
        rw [left y by']
        exact Or.inr (above _ _ (base.stays _ by') (base.idem _ by') (next.stays _ jx))
      | inr jy =>
        rw [right y jy]
        exact next.chain _ _ jx jy
  · intro x y hx hy eq le
    cases hx with
    | inl bx =>
      cases hy with
      | inl by' => exact base.anti _ _ bx by' ((left _ bx).symm.trans (eq.trans (left _ by'))) le
      | inr jy => exact False.elim (distinct x y bx jy eq)
    | inr jx =>
      cases hy with
      | inl by' => exact False.elim (distinct y x by' jx eq.symm)
      | inr jy => exact next.anti _ _ jx jy ((right _ jx).symm.trans (eq.trans (right _ jy))) le

theorem Gallery.preserve {V : P → Prop} {c : P} (row : Gallery B r V c)
    (sub : ∀ x, B x → K x) (agree : ∀ x, B x → s x = r x)
    (retains : ∀ x, K x → B (s x) → B x) : Gallery K s V c := by
  refine ⟨sub _ row.1,(agree _ row.1).trans row.2.1,?_⟩
  intro x hx eq
  have bx := retains x hx (eq.symm ▸ row.1)
  exact row.2.2 x bx ((agree _ bx).symm.trans eq)

def Additional (J K : P → Prop) (x : P) := K x ∧ ¬ J x

theorem Panel.insert (base : Panel O J r) (sub : ∀ x, J x → K x)
    (e : Subtype (Additional J K) → P) (sep : Separates e)
    (ok : ∀ x, Gallery J r (Incomp O x.val) (e x)) :
    ∃ s, Panel O K s ∧ (∀ x, J x → s x = r x) ∧ ∀ x, K x → Fixed s x → J x := by
  let ⟨s,add,old⟩ := splitMap (Additional J K) e (fun x => r x.val)
  have stays (x : P) (jx : J x) : s x = r x := old ⟨x,fun h => h.2 jx⟩
  have fixed (x : P) (kx : K x) : J (s x) ∧ Fixed r (s x) := by
    by_cases jx : J x
    · rw [stays x jx]
      exact ⟨base.stays _ jx,base.idem _ jx⟩
    · have eq : s x = e ⟨x,kx,jx⟩ := add ⟨x,kx,jx⟩
      rw [eq]
      exact ⟨(ok _).1,(ok _).2.1⟩
  have cross (x y : P) (jx : J x) (ky : K y) (ny : ¬ J y) (eq : s x = s y) :
      Incomp O y x :=
    (ok ⟨y,ky,ny⟩).2.2 x jx ((stays x jx).symm.trans (eq.trans (add ⟨y,ky,ny⟩)))
  refine ⟨s,⟨fun x kx => sub _ (fixed x kx).1,?_,?_,?_⟩,stays,?_⟩
  · intro x kx
    exact (stays _ (fixed x kx).1).trans (fixed x kx).2
  · intro x y kx ky
    have fx : r (s x) = s x := (fixed x kx).2
    have fy : r (s y) = s y := (fixed y ky).2
    exact fx ▸ fy ▸ base.chain _ _ (fixed x kx).1 (fixed y ky).1
  · intro x y kx ky eq le
    by_cases jx : J x
    · by_cases jy : J y
      · exact base.anti _ _ jx jy ((stays _ jx).symm.trans (eq.trans (stays _ jy))) le
      · exact False.elim ((cross _ _ jx ky jy eq).2 le)
    · by_cases jy : J y
      · exact False.elim ((cross _ _ jy kx jx eq.symm).1 le)
      · exact congrArg Subtype.val (sep ⟨x,kx,jx⟩ ⟨y,ky,jy⟩
          ((add ⟨x,kx,jx⟩).symm.trans (eq.trans (add ⟨y,ky,jy⟩))))
  · intro x kx fx
    have eq : s x = x := fx
    exact eq ▸ (fixed x kx).1

end Fishbone

-- wings/Fishbone/BasePanel.lean
/- Interface for a single wing and its first and later chambers. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P I : Type u} {G : Ladder I} {O : Poset P} {b : P} {a i j k : I}
  {B J K X H : P → Prop} {r s : P → P} {L : Type u} {n : Nat}

abbrev Wing (O : Poset P) (b : P) := Subtype (O.le b)
abbrev WingOrder (O : Poset P) (b : P) := O.induced (O.le b)
def anchor (O : Poset P) (b : P) : Wing O b := ⟨b,O.refl b⟩

def Joined (O : Poset P) (b : P) (B X : P → Prop) (x : P) := B x ∨ O.le b x ∨ X x

/-- A wing can be added to any compatible existing base panel. D names
    potential center exceptions. It suffices that the base fixed points
    avoid D; previously inserted exceptions need not be absent. -/
structure Offer (L : Type u) (O : Poset P) (b : P) (C D : P → Prop) : Prop where
  root : C b
  part : ∀ x, C x → O.le b x
  few : ¬ Wide L C
  bad : ∀ x, D x → Incomp O b x
  extend : ∀ B X r, Panel O B r → (∀ x, C x → B x) → (∀ x, B x → O.le b x → C x) →
    (∀ x, B x → Fixed r x → ¬ D x) → (∀ x, X x → D x ∧ ¬ B x) →
    ∃ s, Panel O (Joined O b B X) s ∧ (∀ x, B x → s x = r x) ∧
      ∀ x, Joined O b B X x → Fixed s x → B x ∨ O.le b x

theorem tinyWing (small : ¬ Wide L (O.le b)) :
    Offer L O b (O.le b) (fun _ => False) := by
  refine ⟨O.refl b,fun _ h => h,small,fun _ h => False.elim h,?_⟩
  intro B X r panel inc _ _ extra
  have eq : Joined O b B X = B := by
    funext x
    apply propext
    exact ⟨fun h => Or.elim h (fun t => t)
      (fun t => Or.elim t (inc _) (fun tx => False.elim (extra _ tx).1)),Or.inl⟩
  exact ⟨r,eq.symm ▸ panel,fun _ _ => rfl,fun _ h _ => Or.inl (eq ▸ h)⟩

def FirstPiece (O : Poset P) (b : P) (p : I → Port (Wing O b)) (a : I) :=
  Lifted (Floor (WingOrder O b) (p a))

def ExceptionAt (O : Poset P) (b : P) (p : I → Port (Wing O b)) (a : I) (x : P) :=
  Incomp O b x ∧ ¬ ∀ y : Wing O b, Roof (WingOrder O b) (p a) y → O.le x y.val

def Cell (G : Ladder I) (O : Poset P) (b : P) (p : I → Port (Wing O b)) (a i : I) :=
  Lifted (Chamber G (WingOrder O b) p a i)

def Shelf (G : Ladder I) (O : Poset P) (b : P) (p : I → Port (Wing O b)) (a k : I) :=
  Lifted (Outer G (WingOrder O b) p a k)

def Deck (G : Ladder I) (O : Poset P) (b : P) (p : I → Port (Wing O b)) (a k : I)
    (B : P → Prop) (x : P) := B x ∨ Shelf G O b p a k x

structure WingState (G : Ladder I) (O : Poset P) (b : P) (p : I → Port (Wing O b))
    (a k : I) : Prop where
  sys : PortSystem G (WingOrder O b) k p
  start : G.Available a
  bounds : G.lt a k
  narrow : ¬ Wide (G.size a) (Incomp O b)
  limit : ¬ G.Available k
  near : NearTop G k (WingOrder O b)

structure CompatibleBase (O : Poset P) (b : P) (p : I → Port (Wing O b)) (a : I)
    (B : P → Prop) (r : P → P) : Prop where
  panel : Panel O B r
  inc : ∀ x, FirstPiece O b p a x → B x
  trace : ∀ x, B x → O.le b x → FirstPiece O b p a x
  good : ∀ x, B x → Fixed r x → ¬ ExceptionAt O b p a x

variable {p : I → Port (Wing O b)} {x y : P}

theorem WingState.root (w : WingState G O b p a k) : FirstPiece O b p a b :=
  Lifted.fromPoint (w.sys.anchor (x:=anchor O b) w.bounds (fun y => y.property))

theorem WingState.few (w : WingState G O b p a k) : ¬ Wide (G.size k) (FirstPiece O b p a) :=
  fun many => w.bounds ((Wide.iffFits.mp many).trans (w.sys.valid a w.bounds).fits.lifted)

theorem firstCell (G : Ladder I) (O : Poset P) (b : P) (p : I → Port (Wing O b)) (a : I) :
    Cell G O b p a a = FirstPiece O b p a := by
  exact congrArg Lifted (initialChamber G (WingOrder O b) p a)

theorem WingState.notBoth (w : WingState G O b p a k)
    (here : FirstPiece O b p a x) (later : Shelf G O b p a k x) : False :=
  (w.sys.valid a w.bounds).disjoint (G.infinite a)
    (here.localize later.source) (later.localize later.source).later

theorem CompatibleBase.apart (base : CompatibleBase O b p a B r) (w : WingState G O b p a k)
    (x : P) (bx : B x) (later : Shelf G O b p a k x) : False :=
  w.notBoth (base.trace x bx later.source) later

theorem CompatibleBase.below (base : CompatibleBase O b p a B r)
    (x y : P) (bx : B x) (fix : Fixed r x) (later : Shelf G O b p a k y) : O.le x y := by
  by_cases up : O.le b x
  · exact floorRoof (WingOrder O b) (p a)
      ((base.trace x bx up).localize up) (later.localize later.source).later
  by_cases down : O.le x b
  · exact O.trans down later.source
  · have all : ∀ z : Wing O b, Roof (WingOrder O b) (p a) z → O.le x z.val :=
      Classical.byContradiction (fun no => base.good x bx fix ⟨⟨up,down⟩,no⟩)
    exact all ⟨y,later.source⟩ (later.localize later.source).later

theorem WingState.unique (w : WingState G O b p a k) (hi : Active G a k i)
    (hj : Active G a k j) (ci : Cell G O b p a i x) (cj : Cell G O b p a j x) : i = j := by
  apply Classical.byContradiction
  intro ne
  cases G.ranks.2 i j ne with
  | inl ij => exact Chamber.separated (ci.localize ci.source) (cj.localize ci.source) w.sys hi.1 hj.2 ij
  | inr ji => exact Chamber.separated (cj.localize ci.source) (ci.localize ci.source) w.sys hj.1 hi.2 ji

end Fishbone

-- wings/Fishbone/BaseRows.lean
/- Supply whole rows at every active chamber, including the shared base. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P I : Type u} {G : Ladder I} {O : Poset P} {b : P} {a i j k : I}
  {B J K X H : P → Prop} {r s : P → P} {L : Type u} {n : Nat}

variable {p : I → Port (Wing O b)} {x y : P}


structure DeckRows (G : Ladder I) (O : Poset P) (b : P) (p : I → Port (Wing O b))
    (a k : I) (B : P → Prop) (s : P → P) : Prop where
  panel : Panel O (Deck G O b p a k B) s
  rise : ∀ j, Active G a k j → G.Available j → ∀ D, p j = .inl D → ∀ z, D z →
    Wide (G.size j) (Gallery (Deck G O b p a k B) s
      (fun y => Cell G O b p a j y ∧ O.le z.val y))
  fall : ∀ i j T, G.lt j k → Transition G p a i j T → ∀ t, T t →
    Wide (G.size i) (Gallery (Deck G O b p a k B) s
      (fun y => Cell G O b p a j y ∧ O.le y t.val))

theorem CompatibleBase.firstRows (base : CompatibleBase O b p a B r)
    (w : WingState G O b p a k) (width : WidthLE O n)
    {D : Wing O b → Prop} (rise : p a = .inl D) {z : Wing O b} (dz : D z) :
    Wide (G.size a) (Gallery B r (fun y => Cell G O b p a a y ∧ O.le z.val y)) := by
  let C := Cell G O b p a a
  have many : Wide (G.size a) C :=
    (w.sys.fullRise (a:=a) ⟨G.refl _,w.bounds⟩ w.start rise).lifted
  have rare : ¬ Wide (G.size a) (fun y => C y ∧ ¬ O.le z.val y) := by
    intro big
    apply w.sys.riseExclusions (a:=a) w.bounds rise dz
    exact (big.pullInside (A:=O.le b) (fun _ h => h.1.source)).mono
      (fun y hy => ⟨hy.1.localize y.property,hy.2⟩)
  have few : ¬ Wide (G.size a) (fun y => (C y ∧ ¬ O.le z.val y) ∨ Incomp O b y) :=
    fun big => Or.elim (big.split (G.infinite a) (fun _ h => h)) rare w.narrow
  have eq : C = FirstPiece O b p a := firstCell G O b p a
  apply base.panel.plenty width (G.infinite a) many (fun x h => base.inc x (eq ▸ h)) few
  intro x y cx hy same bad
  by_cases up : O.le b y
  · have cy : C y := eq.symm ▸ base.trace y hy up
    exact Or.inl ⟨cy,fun le => bad ⟨cy,le⟩⟩
  · refine Or.inr ⟨up,?_⟩
    intro down
    have yle : O.le y x := O.trans down cx.source
    have yx := base.panel.anti _ _ hy (base.inc x (eq ▸ cx)) same.symm yle
    exact up (yx.symm ▸ cx.source)

theorem CompatibleBase.assemble (base : CompatibleBase O b p a B r)
    (w : WingState G O b p a k) (width : WidthLE O n)
    {t : Wing O b → Wing O b} (rows : OuterRows G (WingOrder O b) p a k t) :
    ∃ s, DeckRows G O b p a k B s ∧ ∀ x, B x → s x = r x := by
  let ⟨u,panel,agree⟩ := rows.panel.ambient
  let ⟨s,rep,left,right⟩ := base.panel.joinAbove panel (base.apart w) base.below
  have retainsB (x : P) (hx : Deck G O b p a k B x) (h : B (s x)) : B x := by
    cases hx with
    | inl bx => exact bx
    | inr jx => exact False.elim (base.apart w _ ((right _ jx) ▸ h) (panel.stays _ jx))
  have retainsS (x : P) (hx : Deck G O b p a k B x) (h : Shelf G O b p a k (s x)) :
      Shelf G O b p a k x := by
    cases hx with
    | inl bx => exact False.elim (base.apart w _ (base.panel.stays _ bx) ((left _ bx) ▸ h))
    | inr jx => exact jx
  have outer (j : I) (V : P → Prop) (l : I)
      (big : Wide (G.size l) (Gallery (Outer G (WingOrder O b) p a k) t
        (fun y => Chamber G (WingOrder O b) p a j y ∧ V y.val))) :
      Wide (G.size l) (Gallery (Deck G O b p a k B) s (fun y => Cell G O b p a j y ∧ V y)) := by
    apply (big.ambient agree).mono
    intro c row
    apply (row.preserve (fun _ h => Or.inr h) right retainsS).mono
    intro y h
    let ⟨hy,cy,vy⟩ := h
    exact ⟨⟨hy,cy⟩,vy⟩
  refine ⟨s,⟨rep,?_,?_⟩,left⟩
  · intro j hj avail D rise z dz
    cases G.cases hj.1 with
    | inl eq =>
      subst j
      exact (base.firstRows w width rise dz).mono
        (fun _ h => h.preserve (fun _ hb => Or.inl hb) left retainsB)
    | inr later =>
      exact outer j (O.le z.val) j (rows.rise j ⟨later,hj.2⟩ avail D rise z dz)
  · intro i j T jk tr t ht
    exact outer j (fun y => O.le y t.val) i (rows.fall i j T jk tr t ht)

end Fishbone

-- wings/Fishbone/Requests.lean
/- Assign a failed cut to each remaining point, including external exceptions. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P I : Type u} {G : Ladder I} {O : Poset P} {b : P} {a i j k : I}
  {B J K X H : P → Prop} {r s : P → P} {L : Type u} {n : Nat}

variable {p : I → Port (Wing O b)} {x y : P}


abbrev Jobs (G : Ladder I) (O : Poset P) (b : P) (p : I → Port (Wing O b))
    (a k : I) (B X : P → Prop) :=
  Subtype (Additional (Deck G O b p a k B) (Joined O b B X))

def Demand (G : Ladder I) (O : Poset P) (b : P) (p : I → Port (Wing O b))
    (a k : I) (d : Wing O b → I) (x : P) (i : I) :=
  Lifted (fun y => ¬ Kept G (WingOrder O b) p a k y ∧ d y = i) x ∨
    (ExceptionAt O b p a x ∧ i = a)

variable {d : Wing O b → I}

theorem CompatibleBase.demand (base : CompatibleBase O b p a B r)
    (extra : ∀ x, X x → ExceptionAt O b p a x ∧ ¬ B x)
    (d : Wing O b → I) (x : Jobs G O b p a k B X) : ∃ i, Demand G O b p a k d x.val i := by
  have absent := x.property.2
  cases x.property.1 with
  | inl h => exact False.elim (absent (Or.inl h))
  | inr h =>
    cases h with
    | inl up =>
      refine ⟨d ⟨x.val,up⟩,Or.inl ⟨up,?_,rfl⟩⟩
      intro kept
      cases kept.classify with
      | inl low => exact absent (Or.inl (base.inc _ ⟨up,low⟩))
      | inr high => exact absent (Or.inr ⟨up,high⟩)
    | inr hx => exact ⟨a,Or.inr ⟨(extra _ hx).1,rfl⟩⟩

theorem WingState.capacity (w : WingState G O b p a k)
    (plan : ChamberPlan G (WingOrder O b) p a k d)
    {f : Jobs G O b p a k B X → I} (valid : ∀ x, Demand G O b p a k d x.val (f x)) (i : I) :
    Fits {x // f x = i} (G.size i) := by
  have rare : Fits {x // ExceptionAt O b p a x ∧ i = a} (G.size i) := by
    by_cases h : i = a
    · subst i
      exact (Fits.subset (fun _ h => h.1.1)).trans (Fits.ofFew w.narrow)
    · exact Fits.clear (fun _ hx => h hx.2) _
  apply Fits.trans (Fits.mapFiber (map:=Subtype.val) (target:=fun x => Demand G O b p a k d x i)
    (fun _ _ _ _ h => subEq h) (fun x hx => hx ▸ valid x))
  exact Fits.cover (G.infinite i) (plan.fits i).lifted rare (fun _ h => h)

structure Obstruction (G : Ladder I) (O : Poset P) (b : P) (p : I → Port (Wing O b))
    (a k : I) (x : P) (i : I) : Prop where
  valid : Active G a k i ∧ G.Available i
  floor : ∀ y, Floor (WingOrder O b) (p i) y → ¬ O.le x y.val
  roof : ∀ y, Roof (WingOrder O b) (p i) y → ¬ O.le y.val x
  rise : ∀ D, p i = .inl D → ∃ z, D z ∧ ¬ O.le z.val x
  fall : ∀ T, p i = .inr T → ∃ t, T t ∧ ¬ O.le x t.val

theorem WingState.obstruction (w : WingState G O b p a k)
    (plan : ChamberPlan G (WingOrder O b) p a k d)
    (ask : Demand G O b p a k d x i) : Obstruction G O b p a k x i := by
  cases ask with
  | inl local' =>
    let ⟨hx,lost,eq⟩ := local'
    subst i
    let ⟨active,ready,low,high⟩ := plan.failed _ lost
    let cut := w.sys.valid _ active.2
    refine ⟨⟨active,ready⟩,fun y hy le => low (cut.initial _ y le hy),
      fun y hy le => high (cut.up le hy),?_,?_⟩
    · intro D tag
      apply Classical.byContradiction
      intro no
      apply high
      rw [tag]
      intro z dz
      exact Classical.byContradiction (fun fail => no ⟨z,dz,fail⟩)
    · intro T tag
      apply Classical.byContradiction
      intro no
      apply low
      rw [tag]
      intro t ht
      exact Classical.byContradiction (fun fail => no ⟨t,ht,fail⟩)
  | inr external =>
    let ⟨⟨apart,lost⟩,eq⟩ := external
    subst i
    refine ⟨⟨⟨G.refl _,w.bounds⟩,w.start⟩,?_,?_,?_,?_⟩
    · intro y hy le
      exact lost (fun t ht => O.trans le (floorRoof (WingOrder O b) (p a) hy ht))
    · intro y _ le
      exact apart.1 (O.trans y.property le)
    · intro D tag
      have h := w.sys.anchor (x:=anchor O b) w.bounds (fun y => y.property)
      rw [tag] at h
      exact ⟨anchor O b,h,apart.1⟩
    · intro T tag
      apply Classical.byContradiction
      intro no
      apply lost
      rw [tag]
      intro t ht
      exact Classical.byContradiction (fun fail => no ⟨t,ht,fail⟩)

end Fishbone

-- wings/Fishbone/Delivery.lean
/- Route all requests to distinct whole rows; preserve the old base panel. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P I : Type u} {G : Ladder I} {O : Poset P} {b : P} {a i j k : I}
  {B J K X H : P → Prop} {r s : P → P} {L : Type u} {n : Nat}

variable {p : I → Port (Wing O b)} {x y : P}


def Place (G : Ladder I) (O : Poset P) (b : P) (p : I → Port (Wing O b))
    (a k j : I) (c : P) := Active G a k j ∧ Cell G O b p a j c

theorem DeckRows.routed (rows : DeckRows G O b p a k B s)
    (w : WingState G O b p a k) {d : Wing O b → I}
    (plan : ChamberPlan G (WingOrder O b) p a k d)
    {f : Jobs G O b p a k B X → I} (valid : ∀ x, Demand G O b p a k d x.val (f x)) :
    Routing G p a k f (Place G O b p a k)
      (fun x => Gallery (Deck G O b p a k B) s (Incomp O x.val)) := by
  have obs (x : Jobs G O b p a k B X) := w.obstruction plan (valid x)
  refine ⟨fun x => (obs x).valid,w.capacity plan valid,?_,?_,?_⟩
  · intro i j c hi hj
    exact w.unique hi.1 hj.1 hi.2 hj.2
  · intro x i j T jk tr _ tag
    let ⟨t,ht,miss⟩ := (obs x).fall _ tag
    apply (rows.fall _ _ _ jk tr t ht).mono
    intro c row
    refine ⟨⟨⟨G.weak (G.left tr.1 tr.2.1.1),jk⟩,(row.2.2 c row.1 row.2.1).1⟩,row.mono ?_⟩
    intro y h
    let ⟨cy,le⟩ := h
    let ⟨hy,cell⟩ := cy
    have roof := cell.2 i tr.1 tr.2.1.1
    have eq : p i = p (f x) := tr.2.2.1.trans tag.symm
    rw [eq] at roof
    exact ⟨fun xy => miss (O.trans xy le),(obs x).roof ⟨y,hy⟩ roof⟩
  · intro x D tag
    let ⟨z,dz,miss⟩ := (obs x).rise _ tag
    let ⟨act,av⟩ := (obs x).valid
    apply (rows.rise _ act av _ tag z dz).mono
    intro c row
    refine ⟨⟨act,(row.2.2 c row.1 row.2.1).1⟩,row.mono ?_⟩
    intro y h
    let ⟨⟨hy,cell⟩,le⟩ := h
    exact ⟨(obs x).floor ⟨y,hy⟩ cell.1,fun yx => miss (O.trans le yx)⟩

theorem WingState.offer (w : WingState G O b p a k) (width : WidthLE O n)
    (prior : ∀ i, G.lt i k → SolvedWidth n (G.size i)) :
    Offer (G.size k) O b (FirstPiece O b p a) (ExceptionAt O b p a) := by
  let ⟨d,plan⟩ := w.sys.arrange w.limit w.near w.bounds w.start
  let ⟨t,outer⟩ := w.sys.slabs (width.induced (O.le b)) prior a
  refine ⟨w.root,fun _ h => h.source,w.few,fun _ h => h.1,?_⟩
  intro B X r rep inc trace good extra
  let base : CompatibleBase O b p a B r := ⟨rep,inc,trace,good⟩
  let ⟨s,rows,agree⟩ := base.assemble w width outer
  let f := fun x => Classical.choose (base.demand (G:=G) (k:=k) extra d x)
  have valid (x : Jobs G O b p a k B X) : Demand G O b p a k d x.val (f x) :=
    Classical.choose_spec (base.demand extra d x)
  let ⟨e,sep,ok⟩ := (rows.routed w plan valid).assign w.sys w.limit w.near b
  have subset (x : P) (hx : Deck G O b p a k B x) : B x ∨ O.le b x :=
    Or.elim hx Or.inl (fun later => Or.inr later.source)
  have sub (x : P) (hx : Deck G O b p a k B x) : Joined O b B X x :=
    Or.elim (subset x hx) Or.inl (fun up => Or.inr (Or.inl up))
  let ⟨g,full,kept,closed⟩ := rows.panel.insert sub e sep ok
  exact ⟨g,full,fun x h => (kept x (Or.inl h)).trans (agree x h),
    fun x hx fx => subset x (closed x hx fx)⟩

end Fishbone

-- wings/Fishbone/WingAssembly.lean
/- Produce wing offers at singular sizes, with no regularity assumption at the top. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P I : Type u} {G : Ladder I} {O : Poset P} {b : P} {a i j k : I}
  {B J K X H : P → Prop} {r s : P → P} {L : Type u} {n : Nat}

variable {p : I → Port (Wing O b)} {x y : P}


theorem RegularSize.transport {M : Type u} (reg : RegularSize M)
    (toM : Fits L M) (fromM : Fits M L) : RegularSize L := by
  intro A Q narrow sets each big
  have small : ¬ Fits M A := fun f => narrow (toM.trans f)
  exact reg A Q small sets (fun i h => each i (h.weaken toM)) (big.weaken fromM)

theorem Ladder.topLimit (G : Ladder I) (toG : Fits L (G.size k)) (fromG : Fits (G.size k) L)
    (unc : ¬ Fits L Nat) (sing : ¬ RegularSize L) : ¬ G.Available k := by
  intro available
  cases available with
  | inl h => exact unc (toG.trans h)
  | inr h =>
    let ⟨_,next⟩ := h
    exact sing ((G.regularNext next).transport toG fromG)

theorem SmallInner.dual (small : SmallInner L O) : SmallInner L O.dual :=
  ⟨fun x many => small.neighbors x (many.mono (fun _ h => ⟨h.2,h.1⟩)),
   fun x y many => small.intervals y x (many.mono (fun _ h => ⟨h.2,h.1⟩))⟩

theorem SmallInner.near (small : SmallInner L O) (inf : Fits Nat L)
    (toG : Fits L (G.size k)) (b : P) : NearTop G k (WingOrder O b) := by
  intro x many
  apply Or.elim _ (small.neighbors x.val) (small.intervals b x.val)
  apply (many.lifted.weaken toG).split inf
  intro y h
  let ⟨up,fail⟩ := h
  by_cases down : O.le y x.val
  · exact Or.inr ⟨up,down⟩
  · exact Or.inl ⟨fail,down⟩

theorem SmallInner.narrow (small : SmallInner L O) (toG : Fits L (G.size k))
    (limit : ¬ G.Available k) (b : P) :
    ∃ a, G.Available a ∧ G.lt a k ∧ ¬ Wide (G.size a) (Incomp O b) := by
  have tiny : ¬ Fits (G.size k) (Subtype (Incomp O b)) :=
    fun f => small.neighbors b (Wide.iffFits.mpr (toG.trans f))
  let ⟨i,ik,_,into⟩ := G.room limit tiny
  let ⟨a,ia,av,ak⟩ := G.higher limit ik
  exact ⟨a,av,ak,fun big => ia ((Wide.iffFits.mp big).trans into)⟩

theorem SmallInner.offer (small : SmallInner L O) (width : WidthLE O n) (inf : Fits Nat L)
    (unc : ¬ Fits L Nat) (sing : ¬ RegularSize L) (prior : BelowSolved n L) (b : P) :
    ∃ C D, Offer L O b C D := by
  by_cases big : Wide L (O.le b)
  · let ⟨I,G,k,toG,fromG⟩ := scalesExist inf
    have limit := G.topLimit toG fromG unc sing
    have near := small.near inf toG b
    let ⟨a,av,ak,few⟩ := small.narrow toG limit b
    have solved (i : I) (ik : G.lt i k) : SolvedWidth n (G.size i) :=
      prior _ (Smaller.ofNot (fun f => ik (fromG.trans f)))
    have wing : Fits (G.size k) (Wing O b) := fromG.trans (Wide.iffFits.mp big)
    let ⟨p,sys⟩ := simultaneousPorts (width.induced (O.le b)) wing solved
    have w : WingState G O b p a k := ⟨sys,av,ak,few,limit,near⟩
    have offer := w.offer width solved
    exact ⟨_,_,offer.root,offer.part,fun h => offer.few (h.weaken fromG),offer.bad,offer.extend⟩
  · exact ⟨_,_,tinyWing big⟩

end Fishbone

-- wings/Fishbone/SingularComplete.lean
/- Attach the two wings on opposite sides of the shared center; discharge the original targets. -/
set_option autoImplicit false
namespace Fishbone
universe u
variable {P I : Type u} {G : Ladder I} {O : Poset P} {b : P} {a i j k : I}
  {B J K X H : P → Prop} {r s : P → P} {L : Type u} {n : Nat}

variable {p : I → Port (Wing O b)} {x y : P}


variable {C D E F : P → Prop}

def Center (O : Poset P) (b : P) (C D E F : P → Prop) (x : P) :=
  C x ∨ E x ∨ (Incomp O b x ∧ ¬ D x ∧ ¬ F x)

theorem Offer.combine (upper : Offer L O b C D) (lower : Offer L O.dual b E F)
    (width : WidthLE O n) (inf : Fits Nat L) (prior : BelowSolved n L)
    (few : ¬ Wide L (Incomp O b)) : ∃ s, Represents O s := by
  let B := Center O b C D E F
  have small : ¬ Wide L B := by
    intro many
    have covered := many.mono (A:=fun x => C x ∨ E x ∨ Incomp O b x)
      (fun _ h => Or.elim h Or.inl (fun h => Or.inr (Or.elim h Or.inl (fun h => Or.inr h.1))))
    cases covered.split (A:=C) (B:=fun x => E x ∨ Incomp O b x) inf (fun _ h => h) with
    | inl big => exact upper.few big
    | inr rest => exact Or.elim (rest.split inf (fun _ h => h)) lower.few few
  have below : Smaller (Subtype B) L := Smaller.ofNot (fun f => small (Wide.iffFits.mpr f))
  let ⟨r,panel⟩ := (prior _ below).panel width (Fits.refl _)
  have trace (x : P) (hx : B x) (up : O.le b x) : C x := by
    cases hx with
    | inl h => exact h
    | inr h =>
      cases h with
      | inl e => exact O.antisymm up (lower.part _ e) ▸ upper.root
      | inr out => exact False.elim (out.1.1 up)
  have avoid (x : P) (hx : B x) : ¬ D x ∧ ¬ F x := by
    cases hx with
    | inl h =>
      exact ⟨fun dx => (upper.bad _ dx).1 (upper.part _ h),
        fun fx => (lower.bad _ fx).2 (upper.part _ h)⟩
    | inr h =>
      cases h with
      | inl e =>
        exact ⟨fun dx => (upper.bad _ dx).2 (lower.part _ e),
          fun fx => (lower.bad _ fx).1 (lower.part _ e)⟩
      | inr out => exact out.2
  let ⟨s,first,_,closed⟩ := upper.extend B D r panel (fun _ h => Or.inl h) trace
    (fun x hx _ => (avoid x hx).1) (fun x dx => ⟨dx,fun hx => (avoid x hx).1 dx⟩)
  let J := Joined O b B D
  have trace' (x : P) (hx : J x) (down : O.le x b) : E x := by
    have atRoot (up : O.le b x) : E x := O.antisymm up down ▸ lower.root
    cases hx with
    | inl bx =>
      cases bx with
      | inl h => exact atRoot (upper.part _ h)
      | inr h => exact Or.elim h (fun e => e) (fun o => False.elim (o.1.2 down))
    | inr h => exact Or.elim h atRoot (fun dx => False.elim ((upper.bad _ dx).2 down))
  have good (x : P) (hx : J x) (fix : Fixed s x) : ¬ F x :=
    Or.elim (closed x hx fix) (fun bx => (avoid x bx).2) (fun up fx => (lower.bad _ fx).2 up)
  let Y := fun x => F x ∧ ¬ D x
  have extra (x : P) (yx : Y x) : F x ∧ ¬ J x := by
    refine ⟨yx.1,?_⟩
    intro hx
    cases hx with
    | inl bx => exact (avoid x bx).2 yx.1
    | inr h => exact Or.elim h (lower.bad _ yx.1).2 yx.2
  let ⟨t,last,_,_⟩ := lower.extend J Y s first.dual
    (fun _ e => Or.inl (Or.inr (Or.inl e))) trace' good extra
  have all (x : P) : Joined O.dual b J Y x := by
    by_cases down : O.le x b
    · exact Or.inr (Or.inl down)
    by_cases up : O.le b x
    · exact Or.inl (Or.inr (Or.inl up))
    by_cases dx : D x
    · exact Or.inl (Or.inr (Or.inr dx))
    by_cases fx : F x
    · exact Or.inr (Or.inr ⟨fx,dx⟩)
    · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨⟨up,down⟩,dx,fx⟩)))
  exact ⟨t,fun x => last.dual.idem _ (all x),
    fun x y => last.dual.chain _ _ (all x) (all y),
    fun x y => last.dual.anti _ _ (all x) (all y)⟩

theorem singularStep (n : Nat) : SingularStep.{u} n := by
  intro L inf unc sing prior P O width _ small
  by_cases any : ∃ _ : P, True
  · let ⟨b,_⟩ := any
    let ⟨_,_,upper⟩ := small.offer width inf unc sing prior b
    let ⟨_,_,lower⟩ := small.dual.offer width.dual inf unc sing prior b
    exact upper.combine lower width inf prior (small.neighbors b)
  · exact ⟨id,fun _ => rfl,fun x _ => False.elim (any ⟨x,True.intro⟩),fun _ _ h _ => h⟩

theorem finiteWidthSpine (width : WidthLE O n) : HasSpine O :=
  singularReduction width (singularStep n)

theorem fishboneRepresentatives : FishboneTarget.{u} :=
  fun _ O _ width => (representatives_iff_spine O).mpr (finiteWidthSpine width)

theorem fishbone : FishboneRowsTarget.{u} := targets_iff.mp fishboneRepresentatives

end Fishbone

set_option autoImplicit false
open Fishbone
universe u

/-- Transparent target check: no Fishbone-specific notion appears in
    the hypotheses or conclusion. The original partial order and
    finiteness hypothesis are weak, with no inhabitedness assumption. -/
theorem finiteWidthFishbone (P : Type u) (le : P → P → Prop) (refl : ∀ x, le x x)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (anti : ∀ {x y}, le x y → le y x → x = y)
    (w : Nat)
    (width : ∀ A : P → Prop, (∀ x y, A x → A y → le x y → x = y) →
      ∀ f : Fin (w+1) → P, (∀ i, A (f i)) → ∃ i j, i ≠ j ∧ f i = f j) :
    ∃ C : P → Prop, ∃ rows : (P → Prop) → Prop,
      (∀ x y, C x → C y → le x y ∨ le y x) ∧
      (∀ x, ∃ R, (rows R ∧ R x) ∧ ∀ T, (rows T ∧ T x) → T = R) ∧
      (∀ R, rows R → ∀ x y, R x → R y → le x y → x = y) ∧
      (∀ R, rows R → ∃ c, C c ∧ R c) := by
  let O : Poset P := ⟨le,refl,trans,anti⟩
  let ⟨C,rows,proof⟩ := fishbone P O ⟨w,width⟩
  exact ⟨C,rows,(isSpine_iff_meets O C rows).mp proof⟩

#check finiteWidthFishbone
#print axioms finiteWidthFishbone
#print axioms Fishbone.fishbone
#print axioms Fishbone.fishboneRepresentatives
