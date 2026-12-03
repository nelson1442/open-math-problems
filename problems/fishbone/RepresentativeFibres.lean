import Init

namespace Fishbone

/-- The fixed representatives index a partition into antichains. Each part
    contains exactly one representative, and the representatives form a chain.
    In the intended application, `le` is the order of a poset. -/
theorem representative_fibres {P : Type u} (le : P → P → Prop) (r : P → P)
    (idem : ∀ x, r (r x) = r x)
    (chain : ∀ x y, le (r x) (r y) ∨ le (r y) (r x))
    (anti : ∀ x y, r x = r y → le x y → x = y) :
    ∃ block : {c : P // r c = c} → P → Prop,
      (∀ x, ∃ c, block c x ∧ ∀ d, block d x → d = c) ∧
      (∀ c, block c c.val) ∧
      (∀ c x y, block c x → block c y → le x y → x = y) ∧
      (∀ c d : {c : P // r c = c}, le c.val d.val ∨ le d.val c.val) := by
  refine ⟨fun c x => r x = c.val, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨⟨r x, idem x⟩, rfl, ?_⟩
    intro c hc
    cases c with
    | mk v hv =>
      have h : r x = v := hc
      cases h
      rfl
  · intro c
    exact c.property
  · intro c x y hx hy hxy
    exact anti x y (hx.trans hy.symm) hxy
  · intro c d
    exact c.property ▸ d.property ▸ chain c.val d.val

end Fishbone
