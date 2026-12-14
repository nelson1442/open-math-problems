import PaidCrown
namespace PaidSpark
open PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {i : Int}

theorem work (r : Reach m k l t S Q T R) (h : rank (2*m+1) k l≤rank (2*m+1) K l)
    (y : Int) : P m K l T y+debt m l R y=P m K l S y+debt m l Q y := by
  induction r with
  | root => rfl
  | @next X R T a b x es _ _ u _ la lb ih =>
    have n := nest h la
    have z := nest h lb
    have a' : Low l K (inner l a b) := by unfold inner; split <;> assumption
    have b' : Low l K (outer l a b) := by unfold outer; split <;> assumption
    rw [delta u,drop_debt]
    simp only [a',b',true_and]; omega

theorem sparse (p : Schedule m S Q es) (h : k≤2*m+1) (wide : x≤D m k l)
    (flat : ∀ y, x≤y → curl (P m k l S) y≤1) :
    ray m k l S x≤D m k l-x+1 := by
  apply step_right (P:=fun y => ray m k l S y≤D m k l-y+1)
    (y:=D m k l+1) (by omega) (by rw [PaidTilt.empty p l h (by omega)]; omega)
  intro t u _ ih
  have z := flat (t-1) (by omega)
  have v := PaidEnvelope.slope m k l S (t-1)
  have w := PaidEnvelope.slope m k l S t
  unfold curl at z; rw [show t-1+1=t by omega] at z; omega

/-- A nonzero exterior debt spends a transfer even before the core
    fires: the smaller projection alone necessarily makes this shot. -/
theorem strict (a : Crown m k l S Q x i) (p : Schedule m S Q es)
    (h : K≤2*m+1) (lt : D m k l<D m K l)
    (n : rank (2*m+1) K l≤2*(D m K l-1-i)+2) :
    P m K l S x+debt m l Q x≤roof (D m K l-1) x := by
  obtain ⟨T,R,fs,r,q,b⟩ := fill p k l (x-1)
  have c := a.stay r
  have t := sparse q a.size a.wide.2 (fun y z => b y (by omega))
  have e := c.count
  have v := c.dry q h lt n x (by omega)
  have g := a.odd
  have w := work r (K:=K) (by unfold D at *; omega) x
  omega

theorem dry_blocks (p : Schedule m S Q es) (h : K≤2*m+1)
    (s : Surplus m K l S Q x) (a : Dry m K l S (x-1)) : False := by
  have u : P m K l S (x-1)=roof (D m K l) (x-1) := (saturation p h s).2.2.1
  have v := a _ (Int.le_refl _)
  have w := up (D m K l) (x-1)
  have y := s.span; omega

theorem ground (h : k≤2*m+1) (o : rank (2*m+1) k l=2*D m k l+1)
    (s : Surplus m k l S Q 1) : Crown m k l S Q 1 0 := by
  have x := s.pop
  have v := s.outer
  refine ⟨h,o,⟨s.pos,s.span⟩,by omega,s.inner,by omega,by omega,?_⟩
  intro j a b
  rw [show j=0 by omega]
  have u := ray_desc m k l S 0
  rw [show (0:Int)+1=1 by omega] at u; omega

theorem wide_lock (p : Crown m k l S Q x 0) (g : D m k l+2≤ray m k l S (-1)) :
    Crown m k l S Q x (-1) := by
  refine ⟨p.size,p.odd,p.wide,by omega,p.inner,p.outer,p.count,?_⟩
  intro j a b
  by_cases e : j= -1
  · subst j; omega
  exact p.past _ (by omega) b

theorem unique (q : Schedule m S Q es)
    (p : Crown m k l S Q x (-1)) (h : K≤2*m+1)
    (s : Surplus m K l S Q x) : D m K l≤D m k l := by
  by_cases lt : D m k l<D m K l
  · have d := p.dry q h lt (by unfold D; omega)
    exact (dry_blocks q h s d).elim
  omega

#print axioms strict
#print axioms ground
#print axioms unique
end PaidSpark
