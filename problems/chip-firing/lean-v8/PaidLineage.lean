import Lean
/- Ordered rank batches. A free input may contain several ranks. A rigid
   input is empty or singleton. Copying is legal only from rigid inputs. -/
namespace PaidLineage

abbrev Batch := Int → Int → Prop
abbrev Flags := Int → Prop
abbrev Route := Int → Int → Prop

def Ordered (G : Batch) : Prop :=
  ∀ {i j k l : Int}, i < j → G i k → G j l → l ≤ k

def Width (G : Batch) (r : Flags) : Prop :=
  ∀ {i k l : Int}, r i → G i k → G i l → k = l

def Carry (G : Batch) (f : Route) : Batch :=
  fun j k => ∃ i, f i j ∧ G i k

structure Good (f : Route) (r p : Flags) : Prop where
  mono : ∀ {x y i j : Int}, f x i → f y j → i < j → x ≤ y
  repeatable : ∀ {x i j : Int}, f x i → f x j → i < j → r x
  narrow : ∀ {x y i : Int}, p i → f x i → f y i → x = y ∧ r x

theorem Good.carry {f r p G} (h : Good f r p) (ho : Ordered G) (hw : Width G r) :
    Ordered (Carry G f) ∧ Width (Carry G f) p := by
  constructor
  · intro i j k l hij hk hl
    obtain ⟨x, hxi, hkg⟩ := hk
    obtain ⟨y, hyj, hlg⟩ := hl
    have hxy := h.mono hxi hyj hij
    by_cases he : x = y
    · subst y
      have he := hw (h.repeatable hxi hyj hij) hlg hkg
      omega
    · exact ho (by omega : x < y) hkg hlg
  · intro i k l hi hk hl
    obtain ⟨x, hxi, hkg⟩ := hk
    obtain ⟨y, hyi, hlg⟩ := hl
    obtain ⟨he, hr⟩ := h.narrow hi hxi hyi
    subst y
    exact hw hr hkg hlg

/- The unrestricted route, before clipping the destination to a finite
   interval. A complete exterior is rigid. m,m+1 are the output slots of
   the meeting; s<0 keeps the minimum, s=0 the median, s>0 the maximum. -/
def LR (r : Flags) (x j : Int) : Prop :=
  x = j+1 ∨ (x = j ∧ r x ∧ ¬ r (j+1))
def RL (r : Flags) (x j : Int) : Prop :=
  x = j-1 ∨ (x = j ∧ r x ∧ ¬ r (j-1))

def Meet (r : Flags) (m s : Int) (x j : Int) : Prop :=
  (j < m ∧ LR r x j) ∨
  (j = m ∧ r x ∧ ((s < 0 ∧ x = m+1) ∨ (0 ≤ s ∧ x = m))) ∨
  (j = m+1 ∧ r x ∧ ((0 < s ∧ x = m) ∨ (s ≤ 0 ∧ x = m+1))) ∨
  (m+1 < j ∧ RL r x j)

def Paid (r : Flags) (m s j : Int) : Prop :=
  (j < m ∧ r (j+1)) ∨ (j = m ∧ s < 0) ∨
  (j = m+1 ∧ 0 < s) ∨ (m+1 < j ∧ r (j-1))

theorem sweepLR (r : Flags) : Good (LR r) r (fun j => r (j+1)) := by
  constructor
  · intro x y i j hx hy h
    rcases hx with h1 | ⟨h1,_,_⟩ <;> rcases hy with h2 | ⟨h2,_,_⟩ <;> omega
  · intro x i j hx hy h
    rcases hx with h1 | ⟨_,hr,_⟩
    · rcases hy with h2 | ⟨_,hr,_⟩
      · omega
      · exact hr
    · exact hr
  · intro x y i hi hx hy
    have hx' : x = i+1 := hx.resolve_right (fun a => a.2.2 hi)
    have hy' : y = i+1 := hy.resolve_right (fun a => a.2.2 hi)
    exact ⟨hx'.trans hy'.symm, hx'.symm ▸ hi⟩

theorem sweepRL (r : Flags) : Good (RL r) r (fun j => r (j-1)) := by
  constructor
  · intro x y i j hx hy h
    rcases hx with h1 | ⟨h1,_,_⟩ <;> rcases hy with h2 | ⟨h2,_,_⟩ <;> omega
  · intro x i j hx hy h
    rcases hx with h1 | ⟨_,hr,_⟩
    · rcases hy with h2 | ⟨_,hr,_⟩
      · omega
      · exact hr
    · exact hr
  · intro x y i hi hx hy
    have hx' : x = i-1 := hx.resolve_right (fun a => a.2.2 hi)
    have hy' : y = i-1 := hy.resolve_right (fun a => a.2.2 hi)
    exact ⟨hx'.trans hy'.symm, hx'.symm ▸ hi⟩

theorem meeting (r : Flags) (m s : Int) : Good (Meet r m s) r (Paid r m s) := by
  constructor
  · intro x y i j hx hy h
    unfold Meet LR RL at hx hy
    omega
  · intro x i j hx hy h
    by_cases hr : r x
    · exact hr
    · unfold Meet LR RL at hx hy
      simp only [hr,false_and,and_false,or_false,false_or] at hx hy
      omega
  · intro x y i hi hx hy
    rcases hi with ⟨h1,hp⟩ | ⟨h1,hp⟩ | ⟨h1,hp⟩ | ⟨h1,hp⟩
    · have left : ∀ z, Meet r m s z i → LR r z i := by
        intro z h
        rcases h with ⟨_,a⟩ | ⟨hj,_⟩ | ⟨hj,_⟩ | ⟨hj,_⟩
        · exact a
        all_goals omega
      exact (sweepLR r).narrow hp (left _ hx) (left _ hy)
    · have mid : ∀ z, Meet r m s z i → z=m+1 ∧ r z := by
        intro z h
        rcases h with ⟨hj,_⟩ | ⟨_,hr,hz⟩ | ⟨hj,_⟩ | ⟨hj,_⟩
        · omega
        · exact ⟨by omega,hr⟩
        all_goals omega
      obtain ⟨hxx,hr⟩ := mid _ hx
      exact ⟨hxx.trans (mid _ hy).1.symm,hr⟩
    · have mid : ∀ z, Meet r m s z i → z=m ∧ r z := by
        intro z h
        rcases h with ⟨hj,_⟩ | ⟨hj,_⟩ | ⟨_,hr,hz⟩ | ⟨hj,_⟩
        · omega
        · omega
        · exact ⟨by omega,hr⟩
        · omega
      obtain ⟨hxx,hr⟩ := mid _ hx
      exact ⟨hxx.trans (mid _ hy).1.symm,hr⟩
    · have right : ∀ z, Meet r m s z i → RL r z i := by
        intro z h
        rcases h with ⟨hj,_⟩ | ⟨hj,_⟩ | ⟨hj,_⟩ | ⟨_,a⟩
        all_goals first | exact a | omega
      exact (sweepRL r).narrow hp (right _ hx) (right _ hy)

/-- Restricting a route to an active output interval cannot create a crossing. -/
theorem Good.clip {f r p} (h : Good f r p) (a b : Int) :
    Good (fun x i => a ≤ i ∧ i ≤ b ∧ f x i) r p := by
  constructor
  · intro x y i j hi hj hij
    exact h.mono hi.2.2 hj.2.2 hij
  · intro x i j hi hj hij
    exact h.repeatable hi.2.2 hj.2.2 hij
  · intro x y i hp hi hj
    exact h.narrow hp hi.2.2 hj.2.2

def chain (f g : Route) : Route := fun x j => ∃ i, f x i ∧ g i j

/-- A flexible batch cannot split after an arbitrary intervening transfer. -/
theorem Good.comp {f g r p q} (h : Good f r p) (k : Good g p q) :
    Good (chain f g) r q := by
  constructor
  · intro x y i j hi hj hij
    obtain ⟨u,hxu,hui⟩ := hi
    obtain ⟨v,hyv,hvj⟩ := hj
    have huv := k.mono hui hvj hij
    by_cases eq : u = v
    · subst v
      have eq' := (h.narrow (k.repeatable hui hvj hij) hxu hyv).1
      omega
    · exact h.mono hxu hyv (by omega)
  · intro x i j hi hj hij
    obtain ⟨u,hxu,hui⟩ := hi
    obtain ⟨v,hxv,hvj⟩ := hj
    have huv := k.mono hui hvj hij
    by_cases eq : u = v
    · subst v
      exact (h.narrow (k.repeatable hui hvj hij) hxu hxv).2
    · exact h.repeatable hxu hxv (by omega)
  · intro x y i hp hi hj
    obtain ⟨u,hxu,hui⟩ := hi
    obtain ⟨v,hyv,hvi⟩ := hj
    obtain ⟨eq,hr⟩ := k.narrow hp hui hvi
    subst v
    exact h.narrow hr hxu hyv

inductive History : Flags → Route → Flags → Prop
  | beginAt (r : Flags) : History r (fun x y => x=y) r
  | appendStep {r p q f g} :
      History r f p → Good g p q → History r (chain f g) q

theorem History.sound {r p f} (h : History r f p) : Good f r p := by
  induction h with
  | beginAt =>
    constructor
    · intro x y i j hi hj hij
      change x=i at hi
      change y=j at hj
      omega
    · intro x i j hi hj hij
      change x=i at hi
      change x=j at hj
      omega
    · intro x y i h hi hj
      change x=i at hi
      change y=i at hj
      exact ⟨hi.trans hj.symm,hi.symm ▸ h⟩
  | appendStep _ hstep ih => exact ih.comp hstep

theorem History.preserve {r p f G} (h : History r f p)
    (ho : Ordered G) (hw : Width G r) :
    Ordered (Carry G f) ∧ Width (Carry G f) p := h.sound.carry ho hw

/- Preload all future exterior imports in order on the two exterior rays.
   A pending right side consumes one additional exterior batch B1, so all
   not-yet-used right batches shift left. A pending left is reflected. -/
def Extend (f : Route) (a b dl dr x i : Int) : Prop :=
  (i < a ∧ x = i+dl) ∨ (a ≤ i ∧ i ≤ b ∧ f x i) ∨ (b < i ∧ x = i+dr)

def ExtendFlags (r p : Flags) (a b dl dr i : Int) : Prop :=
  (i < a ∧ r (i+dl)) ∨ (a ≤ i ∧ i ≤ b ∧ p i) ∨ (b < i ∧ r (i+dr))

theorem Good.extend {f r p} (h : Good f r p) {a b dl dr : Int}
    (hab : a ≤ b) (hshift : a+dl ≤ b+dr)
    (hbound : ∀ x i, a ≤ i → i ≤ b → f x i → a+dl ≤ x ∧ x ≤ b+dr) :
    Good (Extend f a b dl dr) r (ExtendFlags r p a b dl dr) := by
  constructor
  · intro x y i j hi hj hij
    rcases hi with ⟨hi,he⟩ | ⟨hi,hi',he⟩ | ⟨hi,he⟩ <;>
      rcases hj with ⟨hj,hf⟩ | ⟨hj,hj',hf⟩ | ⟨hj,hf⟩
    all_goals try exact h.mono he hf hij
    all_goals try omega
    all_goals first
      | have t := hbound y j hj hj' hf; omega
      | have t := hbound x i hi hi' he; omega
  · intro x i j hi hj hij
    rcases hi with ⟨hi,he⟩ | ⟨hi,hi',he⟩ | ⟨hi,he⟩ <;>
      rcases hj with ⟨hj,hf⟩ | ⟨hj,hj',hf⟩ | ⟨hj,hf⟩
    all_goals try exact h.repeatable he hf hij
    all_goals try omega
    all_goals first
      | have t := hbound x j hj hj' hf; omega
      | have t := hbound x i hi hi' he; omega
  · intro x y i hp hi hj
    rcases hi with ⟨hi,he⟩ | ⟨hi,hi',he⟩ | ⟨hi,he⟩ <;>
      rcases hj with ⟨hj,hf⟩ | ⟨hj,hj',hf⟩ | ⟨hj,hf⟩
    all_goals try omega
    all_goals rcases hp with ⟨_,hr⟩ | ⟨_,_,hr⟩ | ⟨_,hr⟩
    all_goals first | exact h.narrow hr he hf | exact ⟨he.trans hf.symm, he.symm ▸ hr⟩ | omega

theorem fullMeeting (r : Flags) {a b m s : Int} (h1 : a ≤ m) (h2 : m < b) :
    Good (Extend (Meet r m s) a b 0 0) r (ExtendFlags r (Paid r m s) a b 0 0) := by
  apply (meeting r m s).extend (by omega) (by omega)
  intro x i hi hj hx
  unfold Meet LR RL at hx
  omega

theorem pendingRight (r : Flags) {a b : Int} (h1 : a ≤ b) :
    Good (Extend (LR r) a b 0 1) r (ExtendFlags r (fun i => r (i+1)) a b 0 1) := by
  apply (sweepLR r).extend h1 (by omega)
  intro x i hi hj hx
  unfold LR at hx
  omega

theorem pendingLeft (r : Flags) {a b : Int} (h1 : a ≤ b) :
    Good (Extend (RL r) a b (-1) 0) r (ExtendFlags r (fun i => r (i-1)) a b (-1) 0) := by
  apply (sweepRL r).extend h1 (by omega)
  intro x i hi hj hx
  unfold RL at hx
  omega

#print axioms Good.carry
#print axioms sweepLR
#print axioms sweepRL
#print axioms meeting
#print axioms Good.clip
#print axioms Good.comp
#print axioms History.sound
#print axioms History.preserve
#print axioms Good.extend
#print axioms fullMeeting
#print axioms pendingRight
#print axioms pendingLeft
end PaidLineage
