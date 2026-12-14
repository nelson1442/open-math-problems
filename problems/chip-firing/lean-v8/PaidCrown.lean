import PaidOrdered
namespace PaidCrown
open PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

variable {i y : Int} {a₁ b₁ : Nat}

/-- At x the selected ray saturates its clock cap, and enough of
    the earlier rays stay full to certify lock at t=i-1. -/
structure Crown (m k : Nat) (l : Bool) (S : Conf) (Q : Clock) (x i : Int) : Prop where
  size : k≤2*m+1
  odd : rank (2*m+1) k l=2*D m k l+1
  wide : 0<x ∧ x≤D m k l
  start : i≤0
  inner : debt m l Q (x-1)=0
  outer : 0≤debt m l Q x
  count : D m k l-x+1+debt m l Q x≤ray m k l S x
  past : ∀ j, i≤j → j<x → D m k l-j+1≤ray m k l S j

theorem Crown.contact (p : Crown m k l S Q x i) (q : Schedule m S Q es) :
    roof (D m k l) (i-1)≤P m k l S (i-1) := by
  have v := capacity q l p.size p.wide.1 p.wide.2
    (by rw [p.inner]; omega) p.outer
  have g := p.count
  have w := p.inner
  have c : H m k l S Q (x-1)=0 := by omega
  have y : roof (D m k l) (x-1)≤P m k l S (x-1) := by
    unfold H at c; unfold roof; omega
  have m1 := p.start
  have m2 := p.wide
  apply step_right (P:=fun j => roof (D m k l) j≤P m k l S j) (by omega) y
  intro j a b ih
  have t := PaidEnvelope.slope m k l S j
  have s := p.past j (by omega) (by omega)
  rw [roof_up]; omega

theorem Crown.move (p : Crown m k l S Q x i)
    (v : Legal (2*m+1) (site m l y) S T a₁ b₁) (q : Valid m S Q) (a : x≤y) :
    Crown m k l T (drop Q (site m l y)) x i := by
  have d := p.inner
  have a1 := p.wide.1
  have g := p.outer
  have c := p.count
  have t : debt m l (drop Q (site m l y)) (x-1)=0 := by
    rw [drop_debt,if_neg (by omega)]; omega
  refine ⟨p.size,p.odd,p.wide,p.start,t,?_,?_,?_⟩
  · exact outward_debt (q.step v) l (x:=x-1) (by omega) (by omega) (by omega)
  · rw [drop_debt,flux v]
    unfold bit; omega
  · intro j b w
    have f := p.past j b w
    rw [flux v]
    unfold bit; omega

theorem Crown.stay (p : Crown m k l S Q x i)
    (u : Reach m K l (x-1) S Q T R) : Crown m k l T R x i := by
  induction u with
  | root => exact p
  | next _ q u h _ _ ih => exact ih.move u q.valid (by omega)

theorem Crown.fence (p : Crown m k l S Q x i) (q : Schedule m S Q es)
    (h : K≤2*m+1) (lt : D m k l<D m K l)
    (n : rank (2*m+1) K l≤2*(D m K l-1-i)+2) :
    P m K l S (D m K l-1)≤0 := by
  have y := p.start
  have o := p.odd
  have g : rank (2*m+1) k l≤rank (2*m+1) K l := by unfold D at *; omega
  have w : D m k l≤D m K l-1-i := by omega
  obtain ⟨u,f,s⟩ := establish q (PaidCharge.scheme _ _ w) g (PaidCharge.start p.size h o n w)
  have z : u≤i := by
    by_cases d : i<u
    · have b := s.ready.strict (i-1) (by omega)
      have c := s.ready.major (i-1)
      have y' := p.contact q; omega
    omega
  have t := s.holds (by omega) (D m K l-1)
  unfold PaidDyad.between PaidCharge.charge at t
  rw [PaidRoof.zero (by omega),PaidRoof.zero (by omega)] at t
  have a := s.ready.major (D m K l-1)
  have b : 0≤roof (u-1) (D m K l-1) := (tri_bound _).1
  omega

theorem Crown.dry (p : Crown m k l S Q x i) (q : Schedule m S Q es)
    (h : K≤2*m+1) (lt : D m k l<D m K l)
    (n : rank (2*m+1) K l≤2*(D m K l-1-i)+2) : Dry m K l S (x-1) := by
  apply Classical.byContradiction; intro bad
  obtain ⟨_,_,_,r,f,w⟩ := witness q h bad
  have c := (p.stay r).fence f h lt n
  omega

#print axioms Crown.contact
#print axioms Crown.move
#print axioms Crown.fence
#print axioms Crown.dry
end PaidCrown
