import Lean

namespace Fishbone.AlternatingPivots

variable {P : Type u}

def Inc (le : P → P → Prop) (x y : P) : Prop :=
  ¬ le x y ∧ ¬ le y x

def WidthTwo (le : P → P → Prop) : Prop :=
  ∀ x y z, Inc le x y → Inc le x z → Inc le y z → False

def Next (le : P → P → Prop) (p z : P) : Prop :=
  ∃ w, Inc le w p ∧ le z w

/-- The next pivot q is chosen among points incomparable with p.
    Compute its blocker ideal inside the first blocker ideal. -/
def Second (le : P → P → Prop) (p q z : P) : Prop :=
  ∃ w, Next le p w ∧ Inc le w q ∧ le z w

private theorem flip {le : P → P → Prop} {x y : P}
    (h : Inc le x y) : Inc le y x := ⟨h.2, h.1⟩

private theorem compareNeighbors {le : P → P → Prop} (width : WidthTwo le)
    {a x y : P} (xa : Inc le x a) (ya : Inc le y a) :
    le x y ∨ le y x := by
  by_cases h : le x y
  · exact Or.inl h
  · exact Or.inr (Classical.byContradiction (fun hyx =>
      width a x y (flip xa) (flip ya) ⟨h, hyx⟩))

private theorem lowOfOutside {le : P → P → Prop} (refl : ∀ x, le x x)
    {p s : P} (out : ¬ Next le p s) (ps : ¬ le p s) : le s p :=
  Classical.byContradiction (fun sp => out ⟨s, ⟨sp, ps⟩, refl s⟩)

private theorem lowMissesBlocker {le : P → P → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) {s p q : P}
    (out : ¬ Next le p s) (sp : le s p) (qp : Inc le q p) :
    Inc le s q :=
  ⟨fun sq => out ⟨q, qp, sq⟩, fun qs => qp.1 (trans qs sp)⟩

/-- The discarded set at one nonpure pivot is a chain. -/
theorem outerStripChain {le : P → P → Prop} (refl : ∀ x, le x x)
    (trans : ∀ {x y z}, le x y → le y z → le x z) (width : WidthTwo le)
    {p q : P} (qp : Inc le q p)
    (cone : ∀ x y, le p x → le p y → le x y ∨ le y x)
    {s t : P} (outs : ¬ Next le p s) (outt : ¬ Next le p t) :
    le s t ∨ le t s := by
  by_cases ps : le p s
  · by_cases pt : le p t
    · exact cone s t ps pt
    · exact Or.inr (trans (lowOfOutside refl outt pt) ps)
  · have sp := lowOfOutside refl outs ps
    by_cases pt : le p t
    · exact Or.inl (trans sp pt)
    · exact compareNeighbors width (lowMissesBlocker (le := le) trans outs sp qp)
        (lowMissesBlocker (le := le) trans outt (lowOfOutside refl outt pt) qp)

/-- Everything retained after two pivots is strictly below every member
    of the first discarded strip, including its points below pivot p. -/
theorem secondStrictlyBelow {le : P → P → Prop} (refl : ∀ x, le x x)
    (trans : ∀ {x y z}, le x y → le y z → le x z) (width : WidthTwo le)
    {p q z s : P} (qp : Inc le q p) (hz : Second le p q z)
    (out : ¬ Next le p s) : le z s ∧ ¬ le s z := by
  let ⟨w, hw, wq, zw⟩ := hz
  let ⟨v, vp, wv⟩ := hw
  have nsw : ¬ le s w := fun sw => out ⟨v, vp, trans sw wv⟩
  have wp : le w p := by
    apply Classical.byContradiction
    intro nwp
    have pw : ¬ le p w := fun pw => vp.2 (trans pw wv)
    exact width p w q ⟨pw, nwp⟩ (flip qp) wq
  have ws : le w s := by
    by_cases ps : le p s
    · exact trans wp ps
    · have sq := lowMissesBlocker (le := le) trans out (lowOfOutside refl out ps) qp
      cases compareNeighbors width wq sq with
      | inl h => exact h
      | inr h => exact False.elim (nsw h)
  exact ⟨trans zw ws, fun sz => nsw (trans sz zw)⟩

/-- Outside a downward-closed cap set of unbounded monotone deadline the
    two remaining candidates have a common incomparable cap. -/
theorem outsideHighIdealTotal {le : P → P → Prop} (width : WidthTwo le)
    (d : P → Nat) (mono : ∀ {x y}, le x y → d x ≤ d y)
    (ideal : P → Prop) (down : ∀ {x y}, le x y → ideal y → ideal x)
    (unbounded : ∀ n, ∃ r, ideal r ∧ n < d r)
    {x y : P} (hx : ¬ ideal x) (hy : ¬ ideal y) : le x y ∨ le y x := by
  let ⟨r, hr, large⟩ := unbounded (d x + d y)
  have xr : Inc le x r := ⟨fun h => hx (down h hr), fun h =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) large) (mono h))⟩
  have yr : Inc le y r := ⟨fun h => hy (down h hr), fun h =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) large) (mono h))⟩
  exact compareNeighbors width xr yr

/-- Tag the two successive strips and the residual ideal below both. -/
inductive Piece (O M I : Type) where
  | outer (x : O)
  | middle (x : M)
  | inner (x : I)

/-- The outer strip has private singleton slots. The middle strip uses
    distinct eligible rows of the inner spinal partition. -/
def joinedRow {O M I K : Type} (oldRow : I → K) (slot : M → K) :
    Piece O M I → Sum O K
  | .outer x => .inl x
  | .middle x => .inr (slot x)
  | .inner x => .inr (oldRow x)

def joinedRep {O M I K : Type} (rep : K → I) : Sum O K → Piece O M I
  | .inl x => .outer x
  | .inr k => .inner (rep k)

theorem joinedSection {O M I K : Type} (oldRow : I → K) (slot : M → K)
    (rep : K → I) (sectionOld : ∀ k, oldRow (rep k) = k)
    (r : Sum O K) : joinedRow oldRow slot (joinedRep rep r) = r := by
  cases r with
  | inl o => rfl
  | inr k => exact congrArg Sum.inr (sectionOld k)

theorem joinedChain {O M I K : Type} (le : Piece O M I → Piece O M I → Prop)
    (rep : K → I)
    (outerTotal : ∀ a b, le (.outer a) (.outer b) ∨ le (.outer b) (.outer a))
    (innerTotal : ∀ k l, le (.inner (rep k)) (.inner (rep l)) ∨
      le (.inner (rep l)) (.inner (rep k)))
    (below : ∀ i o, le (.inner i) (.outer o)) (r s : Sum O K) :
    le (joinedRep rep r) (joinedRep rep s) ∨
      le (joinedRep rep s) (joinedRep rep r) := by
  cases r with
  | inl a =>
    cases s with
    | inl b => exact outerTotal a b
    | inr k => exact Or.inr (below (rep k) a)
  | inr k =>
    cases s with
    | inl b => exact Or.inl (below (rep k) b)
    | inr l => exact innerTotal k l

theorem joinedFibers {O M I K : Type} (le : Piece O M I → Piece O M I → Prop)
    (oldRow : I → K) (slot : M → K)
    (distinct : ∀ a b, slot a = slot b → a = b)
    (oldFiber : ∀ a b, oldRow a = oldRow b → a = b ∨ Inc le (.inner a) (.inner b))
    (whole : ∀ m i, slot m = oldRow i → Inc le (.middle m) (.inner i))
    (x y : Piece O M I) (same : joinedRow oldRow slot x = joinedRow oldRow slot y) :
    x = y ∨ Inc le x y := by
  cases x with
  | outer a =>
    cases y with
    | outer b => exact Or.inl (congrArg Piece.outer (Sum.inl.inj same))
    | middle b => cases same
    | inner b => cases same
  | middle a =>
    cases y with
    | outer b => cases same
    | middle b => exact Or.inl (congrArg Piece.middle (distinct a b (Sum.inr.inj same)))
    | inner b => exact Or.inr (whole a b (Sum.inr.inj same))
  | inner a =>
    cases y with
    | outer b => cases same
    | middle b => exact Or.inr (flip (whole b a (Sum.inr.inj same.symm)))
    | inner b =>
      cases oldFiber a b (Sum.inr.inj same) with
      | inl h => exact Or.inl (congrArg Piece.inner h)
      | inr h => exact Or.inr h

end Fishbone.AlternatingPivots
