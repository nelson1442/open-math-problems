import PaidMoves
namespace PaidShape
open PaidTerminal PaidPhysical PaidMass PaidClock PaidSwitch PaidPass PaidSlice PaidMoves

structure Window (m : Nat) (r : Int) (R Q : Clock) (a b : Int) : Prop where
  span : a < b
  only : ∀ i, r≤width m i → R i=r → a≤i ∧ i<b
  wait : ∀ i, a≤i → i<b → R i=r ∧ Q i=r-1
  lo : R (a-1)=r-1 ∨ R (a-1)=r
  hi : R b=r-1 ∨ R b=r

/-- Shape of the actual sweeps between two exterior gaps a,b. -/
inductive Shape (n : Nat) (S T : Conf) (R : Clock) (r a b : Int) : Prop
  | meeting {X Y : Conf} (i s : Int) (l : R (a-1)=r-1) (u : R b=r-1)
      (li : a≤i) (ui : i<b) (left : LR n a i S X)
      (right : RL n b (i+1) X Y) (endShot : Triple n i s Y T) : Shape n S T R r a b
  | pendingR (l : R (a-1)=r-1) (u : R b=r) (left : LR n a b S T) :
      Shape n S T R r a b
  | pendingL (l : R (a-1)=r) (u : R b=r-1) (right : RL n b a S T) :
      Shape n S T R r a b

variable {n m x y : Nat} {a b i j r : Int} {S X Y Z T : Conf} {R Q : Clock}

theorem Window.left (w : Window m r R Q a b) (ab : a+1<b) :
    Window m r (drop R a) Q (a+1) b := by
  have t := (w.wait a (by omega) w.span).1
  refine ⟨ab,?_,?_,?_,?_⟩
  · intro j wide eq
    have ne : j≠a := by intro e; subst j; unfold drop at eq; omega
    have l := w.only j wide (by unfold drop at eq; omega)
    omega
  · intro j l u
    have e := w.wait j (by omega) u
    unfold drop; omega
  · left; rw [show a+1-1=a by omega]; unfold drop; omega
  · have d := w.hi; unfold drop; omega

theorem Window.right (w : Window m r R Q a b) (ab : a<b-1) :
    Window m r (drop R (b-1)) Q a (b-1) := by
  have t := (w.wait (b-1) (by omega) (by omega)).1
  refine ⟨ab,?_,?_,?_,?_⟩
  · intro j wide eq
    have ne : j≠b-1 := by intro e; subst j; unfold drop at eq; omega
    have l := w.only j wide (by unfold drop at eq; omega)
    omega
  · intro j l u
    have e := w.wait j l (by omega)
    unfold drop; omega
  · have d := w.lo; unfold drop; omega
  · left; unfold drop; omega

theorem Shape.addL (u : Pair n a S X) (l : R (a-1)=r-1) (ab : a+1<b) (ra : R a=r)
    (w : Shape n X T (drop R a) r (a+1) b) : Shape n S T R r a b := by
  cases w with
  | meeting i s _ t p q v k z =>
    exact .meeting i s l (by unfold drop at t; omega) (by omega) q (prependL u v) k z
  | pendingR _ t v => exact .pendingR l (by unfold drop at t; omega) (prependL u v)
  | pendingL t _ _ =>
    have pr : drop R a (a+1-1) = R a-1 := by rw [show a+1-1=a by omega]; unfold drop; omega
    -- A pending left exterior is impossible once its firing has occurred.
    omega

theorem Shape.addR (u : Pair n (b-1) S X) (t : R b=r-1) (ab : a<b-1)
    (rb : R (b-1)=r)
    (w : Shape n X T (drop R (b-1)) r a (b-1)) : Shape n S T R r a b := by
  cases w with
  | meeting i s l _ p q v k z =>
    obtain ⟨Y,g,h⟩ := exchange u v q
    exact .meeting i s (by unfold drop at l; omega) t p (by omega) g (prependR h k) z
  | pendingR _ t' _ => unfold drop at t'; omega
  | pendingL l _ k => exact .pendingL (by unfold drop at l; omega) t (prependR u k)

theorem last (p : Band m r X (drop R i) T Q) (w : Window m r R Q a b)
    (eq : a+1=b) (ai : i=a) : T=X := by
  have ra := (w.wait a (by omega) w.span).1
  cases p with
  | nil => rfl
  | cons j _ e wide _ =>
    have ne : j≠i := by intro u; subst j; subst i; unfold drop at e; omega
    have t := w.only j wide (by unfold drop at e; omega)
    omega

theorem classify (p : Band m r S R T Q) (v : Valid m S R)
    (w : Window m r R Q a b) : Shape (2*m+1) S T R r a b := by
  induction p generalizing a b with
  | nil =>
    have t := w.wait a (Int.le_refl _) w.span; omega
  | @cons S R X T Q x y i u eq wide tail ih =>
    have ai := w.only i wide eq
    have needed := (v.needed u).2
    have size := has_pair u
    have massEq := v.occ i
    unfold force stable at massEq
    rw [if_pos (by unfold width at needed; omega),eq] at massEq
    have lo := w.lo
    have hi := w.hi
    by_cases one : a+1=b
    · have e : i=a := by omega
      have z := last tail w one e
      subst T
      subst i
      subst b
      by_cases l : R (a-1)=r
      · have h : R (a+1)=r-1 := by omega
        have pr := isPair u (by omega)
        apply Shape.pendingL l h
        apply prependR (b:=a+1) (by simpa using pr)
        rw [show a+1-1=a by omega]
        exact .start
      by_cases t : R (a+1)=r
      · have pr := isPair u (by omega)
        exact .pendingR (by omega) t (.next .start pr)
      obtain ⟨s,z⟩ := isTriple u (by omega)
      exact .meeting a s (by omega) (by omega) (by omega) (by omega) .start .start z
    have ab : a+1<b := by omega
    by_cases atLeft : i=a
    · subst i
      have more := (w.wait (a+1) (by omega) ab).1
      have pr := isPair u (by omega)
      exact Shape.addL pr (by omega) ab eq (ih (v.step u) (w.left ab))
    by_cases atRight : i=b-1
    · subst i
      have more := (w.wait (b-1-1) (by omega) (by omega)).1
      rw [show b-1+1=b by omega] at massEq
      have pr := isPair u (by omega)
      exact Shape.addR pr (by omega) (by omega) eq (ih (v.step u) (w.right (by omega)))
    have x1 := (w.wait (i-1) (by omega) (by omega)).1
    have x2 := (w.wait (i+1) (by omega) (by omega)).1
    omega

#print axioms Shape.addR
#print axioms classify
end PaidShape
