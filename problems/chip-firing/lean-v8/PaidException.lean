import PaidDoor
namespace PaidException
open PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

structure Exceptional (g : Door m C l) (k : Nat) : Prop where
  bound : k≤2*m+1
  odd : rank (2*m+1) k l=2*D m k l+1
  wall : PaidWall.Wall m k l (C m).pos (C m).rem
  after : Surplus m k l g.X g.postclock 2

variable {g : Door m C l}

theorem prev (g : Door m C l) : debt m l (C m).rem 0=0 := by
  have z := g.clocks.1
  rw [g.eq,drop_debt,if_pos rfl] at z; omega

theorem Exceptional.seed (u : Exceptional g k) :
    Low l k (outer l g.i g.j) ∧ ray m k l (C m).pos 1 = D m k l := by
  have a := u.after
  have b := g.last
  unfold Door.postclock at a b
  rw [g.turn] at a b
  have x := (inner_transfer g.mid g.opened b u.bound (by omega) a).2.2.2
  have y := u.wall 1 (by omega) (by have z:=u.after.span;omega) g.pend
    (by rw [show (1:Int)-1=0 by omega,prev g];omega) (by rw [show (1:Int)-1=0 by omega,prev g]; omega)
  rw [flux g.central] at x
  simp only [bit, show (0:Int)≠1 by omega, false_and, show (1:Int)-1=0 by omega,
    true_and,↓reduceIte] at x
  split at x <;> first | omega | exact ⟨by assumption,by omega⟩

theorem away {a b i : Nat} (p : Legal (2*m+1) (site m l t) S T a b)
    (v : i<2*m+1) (s : S i=site m l x) (ne : t≠x) : T i=site m l x := by
  have d : site m l t≠site m l x := by unfold site; split <;> omega
  rw [p.move i v,if_neg (by intro h;subst i;exact d (p.l.symm.trans s)),
    if_neg (by intro h;subst i;exact d (p.r.symm.trans s)),s]

theorem Exceptional.crown (u : Exceptional g k) : Crown m k l g.X g.postclock 2 (-1) := by
  have a := (emit g.central).1
  rw [show (0:Int)-1= -1 by omega] at a
  have b := away g.opened (in_bound g.central l) a (by omega)
  have s := u.after
  have f := ray_drop (in_bound g.central l) b (inner_low g.central u.seed.1)
  rw [show (-1:Int)+1=0 by omega] at f
  have e := (emit g.opened).2
  have o := all_low g.last u.bound s (Int.le_refl _) (saturation g.last u.bound s).2.2.2
    (out_bound g.opened l) e
  have z := (emit g.opened).1
  rw [show (1:Int)-1=0 by omega] at z
  have y := ray_drop (in_bound g.opened l) z (inner_low g.opened o)
  rw [show (0:Int)+1=1 by omega] at y
  have v := ray_desc m k l g.X 1
  rw [show (1:Int)+1=2 by omega] at v
  have ox := s.outer
  have q := s.pop
  refine ⟨u.bound,u.odd,⟨s.pos,s.span⟩,by omega,s.inner,by omega,by omega,?_⟩
  intro j lo hi
  have : j= -1 ∨ j=0 ∨ j=1 := by omega
  rcases this with h|h|h <;> subst j <;> omega

theorem Exceptional.unique (u : Exceptional g k) (v : Exceptional g K) : k=K := by
  have y := PaidSpark.unique g.last u.crown v.bound v.after
  have z := PaidSpark.unique g.last v.crown u.bound u.after
  have eq : rank (2*m+1) k l=rank (2*m+1) K l := by rw [u.odd,v.odd];omega
  have h := u.bound; have h' := v.bound
  cases l <;> simp [rank] at eq <;> omega

#print axioms Exceptional.seed
#print axioms Exceptional.crown
#print axioms Exceptional.unique
end PaidException
