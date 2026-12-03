import Lean

namespace Fishbone.NonterminalCut

variable {P : Type u}

def Inc (le : P → P → Prop) (x y : P) : Prop :=
  ¬ le x y ∧ ¬ le y x

def WidthThree (le : P → P → Prop) : Prop :=
  ∀ a b c d, Inc le a b → Inc le a c → Inc le a d →
    Inc le b c → Inc le b d → Inc le c d → False

/-- Every initial member either persists at the countable intersection
    or leaves at some successor strip. -/
theorem kernelOrStrip (J : Nat → P → Prop) {x : P} (hx : J 0 x) :
    (∀ n, J n x) ∨ ∃ n, J n x ∧ ¬ J (n+1) x := by
  by_cases lost : ∃ n, J n x ∧ ¬ J (n+1) x
  · exact Or.inr lost
  · apply Or.inl
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      exact Classical.byContradiction (fun hn => lost ⟨n, ih, hn⟩)

theorem uniqueStrip (J : Nat → P → Prop)
    (nested : ∀ i j, i ≤ j → ∀ x, J j x → J i x)
    {x : P} {m n : Nat} (hm : J m x ∧ ¬ J (m+1) x)
    (hn : J n x ∧ ¬ J (n+1) x) : m = n := by
  have notLT : ¬ m < n := fun h => hm.2 (nested (m+1) n h x hn.1)
  have notGT : ¬ n < m := fun h => hn.2 (nested (n+1) m h x hm.1)
  exact Nat.le_antisymm (Nat.ge_of_not_lt notGT) (Nat.ge_of_not_lt notLT)

/-- All surviving representatives in the residual intersection lie
    below any point of any selected outer strip. -/
theorem kernelBelowStrip (le : P → P → Prop) (J strip : Nat → P → Prop)
    (separated : ∀ n x s, J (n+2) x → strip n s → le x s)
    {x s : P} (hx : ∀ n, J n x) {n : Nat} (hs : strip n s) : le x s :=
  separated n x s (hx (n+2)) hs

private theorem flip {le : P → P → Prop} {x y : P}
    (h : Inc le x y) : Inc le y x := ⟨h.2, h.1⟩

/-- The rightmost of three past witnesses is a witness for all three
    when surviving points are below no point of the consumed prefix. -/
theorem commonPastWitness (le : P → P → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (past cap : P → Prop)
    (total : ∀ a b, past a → past b → le a b ∨ le b a)
    (noBelow : ∀ x a, cap x → past a → ¬ le x a)
    (hit : ∀ x, cap x → ∃ a, past a ∧ Inc le x a)
    {x y z : P} (hx : cap x) (hy : cap y) (hz : cap z) :
    ∃ a, past a ∧ Inc le x a ∧ Inc le y a ∧ Inc le z a := by
  have upper (a b : P) (ha : past a) (hb : past b) :
      ∃ c, past c ∧ le a c ∧ le b c := by
    cases total a b ha hb with
    | inl ab =>
      have bb : le b b := (total b b hb hb).elim id id
      exact ⟨b, hb, ab, bb⟩
    | inr ba =>
      have aa : le a a := (total a a ha ha).elim id id
      exact ⟨a, ha, aa, ba⟩
  let ⟨a, ha, xa⟩ := hit x hx
  let ⟨b, hb, yb⟩ := hit y hy
  let ⟨c, hc, zc⟩ := hit z hz
  let ⟨d, hd, ad, bd⟩ := upper a b ha hb
  let ⟨e, he, de, ce⟩ := upper d c hd hc
  exact ⟨e, he,
    ⟨noBelow x e hx he, fun ex => xa.2 (trans ad (trans de ex))⟩,
    ⟨noBelow y e hy he, fun ey => yb.2 (trans bd (trans de ey))⟩,
    ⟨noBelow z e hz he, fun ez => zc.2 (trans ce ez)⟩⟩

theorem newCapsWidthTwo (le : P → P → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (width : WidthThree le) (past cap : P → Prop)
    (total : ∀ a b, past a → past b → le a b ∨ le b a)
    (noBelow : ∀ x a, cap x → past a → ¬ le x a)
    (hit : ∀ x, cap x → ∃ a, past a ∧ Inc le x a)
    {x y z : P} (hx : cap x) (hy : cap y) (hz : cap z)
    (xy : Inc le x y) (xz : Inc le x z) (yz : Inc le y z) : False := by
  let ⟨a, _, xa, ya, za⟩ := commonPastWitness le trans past cap total noBelow hit hx hy hz
  exact width a x y z (flip xa) (flip ya) (flip za) xy xz yz

theorem noRemainingPredecessor (le : P → P → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (past tail cap : P → Prop)
    (ordered : ∀ a b, past a → tail b → le a b)
    (hit : ∀ x, cap x → ∃ a, past a ∧ Inc le x a)
    {x b : P} (hx : cap x) (hb : tail b) : ¬ le b x := by
  let ⟨a, ha, hax⟩ := hit x hx
  exact fun h => hax.2 (trans (ordered a b ha hb) h)

end Fishbone.NonterminalCut
