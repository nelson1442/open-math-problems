import PaidHalt

namespace PaidStack
open PaidTerminal PaidPhysical PaidSwitch PaidNormalize PaidConflict PaidClock PaidMass PaidHalt

/-- The physical process on integer sites with chips labelled 0,…,n−1.
    Values at other indices play no role. -/
inductive Reachable (n : Nat) : Conf → Prop
  | origin : Reachable n (fun _ => 0)
  | fire {S T : Conf} {x y : Nat} :
      Reachable n S → x<y → y<n → S x=S y →
      (∀ i, i<n → T i=if i=x then S i-1 else if i=y then S i+1 else S i) →
      Reachable n T

def Separated (n : Nat) (S : Conf) := ∀ i j, i<j → j<n → S i≠S j

variable {m n x y : Nat} {S T : Conf} {j : Int}

def shift (j : Int) (S : Conf) : Conf := fun i => S i+j

theorem translated (p : Reachable (2*m+1) S) :
    ∃ shots, Path m (shift m S) shots := by
  induction p with
  | origin =>
    rw [show shift (m:Int) (fun _ => 0)=center m by funext i;simp [shift,center]]
    exact ⟨_,.start⟩
  | @fire S T x y _ a b c f ih =>
    obtain ⟨shots,w⟩ := ih
    have g : Legal (2*m+1) (S x+m) (shift m S) (shift m T) x y := by
      refine ⟨a,b,rfl,by unfold shift;omega,?_⟩
      intro i e
      unfold shift;rw [f i e]
      by_cases v : i=x
      · subst i;simp;omega
      by_cases z : i=y
      · subst i;simp [v];omega
      simp [v,z]
    exact ⟨_,Path.next ⟨S x+m,x,y⟩ w g⟩

theorem back {shots : List Shot} (p : Path m S shots) :
    Reachable (2*m+1) (shift (-(m:Int)) S) := by
  induction p with
  | start =>
    rw [show shift (-(m:Int)) (center m)=(fun _ => 0) by funext i;simp [shift,center];omega]
    exact .origin
  | @next S T _ e _ u ih =>
    refine Reachable.fire ih u.lt u.bound (by simp [shift,u.l,u.r]) ?_
    intro i b
    unfold shift;rw [u.move i b]
    by_cases a : i=e.low
    · subst i;simp [u.l];omega
    by_cases c : i=e.high
    · subst i;simp [a,u.r];omega
    simp [a,c]

theorem separated (h : Separated n S) : Halted n S := by
  intro j;unfold mass;apply sum_single
  · intro i _;unfold atSite;omega
  intro i l b p a c
  unfold atSite at a c
  exact h i l b p (by omega)

theorem no_pair (h : Halted n S) : Separated n S := by
  intro i l a b c
  let T : Conf := fun x => if x=i then S i-1 else if x=l then S i+1 else S x
  have q : Legal n (S i) S T i l := ⟨a,b,rfl,c.symm,fun _ _ => rfl⟩
  have t := has_pair q
  have v := h (S i);omega

theorem translate_sep (p : Separated n S) (j : Int) : Separated n (shift j S) := by
  intro i x a b
  have h := p i x a b;unfold shift;omega

theorem translate_count (n : Nat) (S : Conf) (j : Int) : disorder n (shift j S)=disorder n S := by
  unfold disorder;apply PaidTerminal.ext
  intro i _;apply PaidTerminal.ext;intro k _
  simp [shift]

/-- Every finite legal play from a single stack which ends with distinct
    chip positions has at most m inversions for n=2m+1. -/
theorem upper (p : Reachable (2*m+1) S) (h : Separated (2*m+1) S) :
    disorder (2*m+1) S ≤ m := by
  obtain ⟨_,r⟩ := translated p
  rw [←translate_count _ _ (m:Int)]
  exact PaidHalt.odd r (separated (translate_sep h _))

#print axioms translated
#print axioms back
#print axioms upper
end PaidStack
