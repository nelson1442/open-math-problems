import PaidFence
namespace PaidErase
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidSwitch PaidGeometry PaidCurve
  PaidPlateau PaidFlux PaidRoof PaidShadow PaidDyad PaidConvex PaidFence
open scoped Classical

variable {m k K a b i n : Nat} {S T : Conf} {l : Bool}
  {t d j y r x v u z e : Int} {A B V W f g : Pot} {Q : Clock} {es : List Event}

def erase (e : Int) : Fence := fun u f t => roof (e-1) t + max (u-t) 0 - f t

theorem calc_erase (e u : Int) (f : Pot) (t : Int) :
    curl (erase e u f) t =
      (if t≤e-1 then 1 else 0)+(if u=t then 1 else 0)-curl f t := by
  have a := bend (e-1) t
  have b := max_delta u t
  unfold curl erase at *
  rw [show u-(t-1)=u+1-t by omega,show u-(t+1)=u-1-t by omega]
  omega

theorem below (p : Shadow A d u f) (move : Move f y z) (lt : z<u) : y<u-1 := by
  by_cases v : u-1≤y
  · have := move.run (u-1) (by omega) v
    have := p.hole; omega
  omega

theorem scheme (d e : Int) : Scheme d 1 d (erase e) := by
  constructor
  · intro A f u p convex low high t
    rw [calc_erase]
    by_cases eq : u=t
    · subst t
      have := p.occ (Int.le_refl _) high; omega
    · have := convex t; omega
  · intro A B W f u y z p convex lo hi lu mv old cb nb change t
    have gap : erase e u f t ≤ erase e (pushed u z) (lower f z) t := by
      unfold erase pushed lower; omega
    have previous := old t
    rcases change with c|⟨a,b⟩
    · rw [c]; omega
    rw [b]
    by_cases grow : t≤y ∧ z≤t ∧ (z≠u ∨ u<t)
    · have h : ∀ i, t≤i → i≤y → curl (erase e u f) i≤0 := by
        intro i l r
        rw [calc_erase,mv.run i (by omega) r]
        by_cases q : z<u
        · have := below p mv q; omega
        · omega
      have := strict_run old cb grow.1 h a
      omega
    · unfold erase at previous; unfold erase lower pushed; omega

theorem start (h : k≤2*m+1) (h' : K≤2*m+1)
    (a : rank (2*m+1) k l=2*d) (b : rank (2*m+1) K l=2*e)
    (w : d<e) :
    PaidFence.State d 1 d (erase e) (P m k l (center m)) (between m k K l (center m))
      1 (cap (2*d)) := by
  have nn := (rank_ok (2*m+1) k l h).1
  have o := shadow_origin l h
  unfold D at o
  dsimp only at o
  rw [a,show 2*d/2=d by omega,if_pos rfl] at o
  refine ⟨o,convex_start (by omega),by omega,?_⟩
  intro _ t
  unfold between erase
  rw [init_pot _ _ _ h',init_pot _ _ _ h,a,b]
  have m := mono (show d≤e-1 by omega)
  by_cases pos : 0≤t
  · rw [cap,if_pos pos,show 2*d/2=d by omega,show max (-t) 0=0 by omega,
        Int.mul_zero,Int.mul_zero]
    have g := m t
    change 0-0≤roof (e-1) t+max (1-t) 0-roof d t
    omega
  · have g := m (-t)
    have v := (mirror (e-1) (by omega) (x:= -t) (by omega)).1
    rw [Int.neg_neg,show 2*(e-1)+1=2*e-1 by omega, Int.sub_mul,Int.one_mul] at v
    rw [negative _ (by omega),show 2*d/2=d by omega,show max (-t) 0= -t by omega,
      show triangle (d+t)=roof d (-t) by unfold roof; rw [Int.sub_neg],Int.mul_neg]
    rw [Int.mul_neg] at v ⊢
    omega

theorem separation (s : PaidFence.State d 1 d (erase e) A B u f) (lt : d<e)
    (i : x<d) (a : A x=roof d x) (j : t<e) : A t+B t<roof e t := by
  have h := s.ready
  have b : u≤d := by
    by_cases q : x<u-1
    · have := h.strict x q; have := h.major x; omega
    omega
  have v := s.holds b t
  have z := h.major t
  unfold erase at v
  rw [up e t]; omega

/-- Simultaneous contact is impossible even at *different* coordinates. -/
theorem forbid (p : Schedule m S Q es) (h : k≤2*m+1) (h' : K≤2*m+1)
    (a : rank (2*m+1) k l=2*d) (b : rank (2*m+1) K l=2*e)
    (lt : d<e) (i : x<d) (contact : P m k l S x=roof d x) (j : t<e) :
    P m K l S t < roof e t := by
  obtain ⟨_,_,s⟩ := establish p (scheme d e) (by omega : rank (2*m+1) k l≤rank (2*m+1) K l)
    (start h h' a b lt)
  have z := separation s lt i contact j
  unfold between at z; omega

#print axioms scheme
#print axioms start
#print axioms separation
#print axioms forbid
end PaidErase
