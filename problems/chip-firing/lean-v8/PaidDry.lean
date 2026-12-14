import PaidFill
namespace PaidDry
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill
open scoped Classical

/-- Dry x: no sequence of selected-only firings on y>x can reach D,
    as witnessed by a triangular obstacle one unit below the endpoint. -/
def Dry (m k : Nat) (l : Bool) (S : Conf) (x : Int) :=
  ∀ t, x≤t → P m k l S t≤roof (D m k l-1) t

variable {m k K a b i n : Nat} {S T X : Conf} {l : Bool}
  {t d j y r x v u z e : Int} {Q R : Clock} {es fs : List Event}

theorem Dry.weaker (p : Dry m k l S x) (a : x≤t) : Dry m k l S t :=
  fun i h => p i (by omega)

theorem Dry.keep (p : Dry m k l S x) (leg : Legal (2*m+1) j S T a b)
    (c : j=site m l x → Low l k a → Low l k b → P m k l S x<roof (D m k l-1) x) :
    Dry m k l T x := by
  intro t h
  have g := p t h
  rcases increase leg k l t with v|⟨w,u,v,r⟩
  · omega
  by_cases eq : t=x
  · subst t; have := c w u v; omega
  have f := crowded leg w u v
  have q := bend (D m k l-1) t
  have w1 := p (t-1) (by omega)
  have w2 := p (t+1) (by omega)
  unfold curl at q; omega

theorem Dry.off (p : Dry m k l S x) (leg : Legal (2*m+1) j S T a b)
    (ne : j≠site m l x) : Dry m k l T x :=
  p.keep leg (fun v => (ne v).elim)

theorem monotone (r : Reach m k l x S Q T R) (t : Int) :
    P m k l S t≤P m k l T t := by
  induction r with
  | root => omega
  | @next X R T a b y _ _ _ u _ lo hi ih =>
    have w := delta u k t
    have v : Low l k (inner l a b) := by unfold inner; split <;> assumption
    have z : Low l k (outer l a b) := by unfold outer; split <;> assumption
    simp only [v,z,true_and] at w; omega

theorem fixed (r : Reach m k l x S Q T R) (g : t≤x) (K : Nat) :
    ray m K l T t=ray m K l S t ∧ debt m l R t=debt m l Q t := by
  induction r with
  | root => exact ⟨rfl,rfl⟩
  | next _ _ u a _ _ ih =>
    rw [drop_debt,flux u]
    unfold PaidProfile.bit; omega

theorem cascade (p : Schedule m S Q es) (h : k≤2*m+1)
    (g : ∀ y, x<y → curl (P m k l S) y≤1)
    (z : P m k l S (D m k l-1)≤0) :
    Dry m k l S x := by
  intro t a
  let d := D m k l
  by_cases e : d≤t
  · rw [head p l h e]; exact (tri_bound _).1
  let G := roof (d-1)
  let A := P m k l S
  let C (i : Int) := A i≤G i ∧ A i-G i≤A (i+1)-G (i+1)
  have init : C (d-1) := by
    unfold C A G d
    rw [show D m k l-1+1=D m k l by omega,head p l h (t:=D m k l) (by omega),PaidRoof.zero (by omega),
      PaidRoof.zero (by omega)]; omega
  have q := step_right (P:=C) (x:=t) (by omega) init (by
    intro i lo hi c
    have an : curl A i≤1 := g i (by omega)
    have ag : curl G i=1 := by unfold G; rw [bend,if_pos hi]
    unfold C at *
    rw [show i-1+1=i by omega]
    unfold curl at *; omega)
  exact q.1

theorem witness (p : Schedule m S Q es) (h : k≤2*m+1) (g : ¬Dry m k l S x) :
    ∃ T R fs, Reach m k l x S Q T R ∧ Schedule m T R fs ∧ 0<P m k l T (D m k l-1) := by
  obtain ⟨T,R,fs,r,q,s⟩ := fill p k l x
  refine ⟨T,R,fs,r,q,?_⟩
  by_cases z : P m k l T (D m k l-1)≤0
  · apply False.elim; apply g
    intro t a
    have := monotone r t
    have := cascade q h s z t a
    omega
  omega

theorem high (p : Schedule m S Q es) (h : k≤2*m+1)
    (a : 0<P m k l S (D m k l-1)) :
    ∃ i, i<2*m+1 ∧ Low l k i ∧ S i=site m l (D m k l) := by
  apply positive
  unfold crowd
  rw [← folded,head p l h (t:=D m k l+1) (by omega),head p l h (t:=D m k l) (by omega)]
  omega

#print axioms Dry.keep
#print axioms fixed
#print axioms cascade
#print axioms witness
#print axioms high
end PaidDry
