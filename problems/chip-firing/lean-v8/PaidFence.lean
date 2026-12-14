import PaidConvex
namespace PaidFence
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidSwitch PaidGeometry PaidCurve
  PaidPlateau PaidFlux PaidRoof PaidShadow PaidDyad PaidConvex
open PaidTerminal (total allZero minus)
open scoped Classical

abbrev Fence := Int → Pot → Pot

/-- A fence is a family of upper bounds for the middle rank block;
    its geometry is controlled by the lower prefix's shadow. -/
structure Scheme (d low high : Int) (G : Fence) : Prop where
  sparse : ∀ {A f u}, Shadow A d u f → Convex f → low≤u → u≤high →
    ∀ t, curl (G u f) t≤1
  mixed : ∀ {A B W f : Pot} {u y z : Int}, Shadow A d u f → Convex f → low≤u → pushed u z≤high →
    z≤u → Move f y z → (∀ t, B t≤G u f t) → Convex B → (∀ t, 0≤B t) →
    ((∀ t, W t=B t) ∨ (1≤curl B y ∧ ∀ t, W t=B t+(if t≤y then 1 else 0))) →
    ∀ t, W t≤G (pushed u z) (lower f z) t

structure State (d low high : Int) (G : Fence) (A B : Pot) (u : Int) (f : Pot) : Prop where
  ready : Shadow A d u f
  convex : Convex f
  start : low≤u
  holds : u≤high → ∀ t, B t≤G u f t

variable {m k K a b i n : Nat} {S T : Conf} {l : Bool}
  {t d j y r x v u z low high : Int} {A B V W f g : Pot} {G : Fence}
  {Q : Clock} {es : List Event}

theorem nonnegative (h : rank (2*m+1) k l≤rank (2*m+1) K l) (S : Conf) (t : Int) :
    0≤between m k K l S t := by
  have v : P m k l S t≤P m K l S t := by
    apply sum_mono
    intro i _
    unfold credit
    by_cases z : Low l k i
    · simp [z,nest h z]
    · rw [if_neg z]; omega
  unfold between; omega

theorem State.carry (s : State d low high G A B u f) (scheme : Scheme d low high G)
    (ma : Convex A) (mb : Convex B) (na : ∀ t, 0≤A t) (nb : ∀ t, 0≤B t)
    (mo : Motion y A B V W) :
    ∃ u' f', u≤u' ∧ u'≤u+1 ∧ State d low high G V W u' f' := by
  have p := s.ready
  have c := s.convex
  have g := s.start
  cases mo with
  | rest a b =>
    refine ⟨u,f,by omega,by omega,p.fixed ?_,c,g,?_⟩
    · intro t; rw [a]; exact p.major t
    · intro i t
      have := s.holds i t; have := b t; omega
  | aa a q b =>
    refine ⟨u,f,by omega,by omega,p.fixed (major_one p a q),c,g,?_⟩
    intro i t; rw [b]; exact s.holds i t
  | bb a q b =>
    refine ⟨u,f,by omega,by omega,p.fixed ?_,c,g,?_⟩
    · intro t; rw [a]; exact p.major t
    · intro i t
      have v := scheme.sparse p c g i y
      have z := separate (s.holds i) (by omega : curl (G u f) y<curl B y)
      have w := s.holds i t
      rw [b]
      by_cases eq : y=t
      · subst t; omega
      · omega
  | mixed a q b =>
    obtain ⟨z,use,hi,w,cn,mj⟩ := PaidConvex.choose p (step_high p q na) (na d) ma c q
    have r : u≤pushed u z := by unfold pushed; omega
    refine ⟨pushed u z,lower f z,r,by unfold pushed; omega,p.shift use hi w ?_,cn,by omega,?_⟩
    · rw [a]; exact mj
    · intro v
      exact scheme.mixed p c g v use w (s.holds (by omega)) mb nb b

theorem State.step (s : State d low high G (P m k l S) (between m k K l S) u f)
    (scheme : Scheme d low high G) (u0 : Legal (2*m+1) j S T a b)
    (h : rank (2*m+1) k l≤rank (2*m+1) K l) :
    ∃ u' f', u≤u' ∧ u'≤u+1 ∧ State d low high G (P m k l T) (between m k K l T) u' f' := by
  apply s.carry (y:=along m l j) scheme (convex_prefix _ _ _ _) (convex_rest h S)
    (nonneg _ _ _ _) (nonnegative h _)
  exact show_step (a:=a) (b:=b) (by rw [site_inv]; exact u0) h

theorem establish (p : Schedule m S Q es) (scheme : Scheme d low high G)
    (h : rank (2*m+1) k l≤rank (2*m+1) K l)
    (start : State d low high G (P m k l (center m)) (between m k K l (center m)) u f) :
    ∃ v g, State d low high G (P m k l S) (between m k K l S) v g := by
  induction p with
  | start => exact ⟨u,f,start⟩
  | next _ _ leg _ _ ih =>
    obtain ⟨_,_,s⟩ := ih
    obtain ⟨v,g,_,_,next⟩ := s.step scheme leg h
    exact ⟨v,g,next⟩

theorem init_pot (m k : Nat) (l : Bool) (h : k≤2*m+1) (t : Int) :
    P m k l (center m) t=rank (2*m+1) k l*max (-t) 0 := by
  unfold P credit
  simp only [center,show along m l m=0 by cases l <;> simp [along]]
  rw [pick,Nat.min_eq_right h,Int.zero_sub]

#print axioms State.carry
#print axioms State.step
#print axioms establish
end PaidFence
