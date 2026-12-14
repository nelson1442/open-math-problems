import PaidDyad
namespace PaidConvex
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidSwitch PaidGeometry PaidCurve
  PaidPlateau PaidFlux PaidRoof PaidShadow PaidDyad
open PaidTerminal (total allZero)
open scoped Classical

def Convex (f : Pot) := ∀ t, 0≤curl f t
variable {m k K a b i n : Nat} {S T : Conf} {l : Bool}
  {t d j y r x v u z : Int} {A B f g : Pot}

theorem convex_prefix (m k : Nat) (l : Bool) (S : Conf) : Convex (P m k l S) := by
  intro t
  unfold curl; rw [folded,← allZero (2*m+1)]
  apply sum_mono; intro i _; rw [allZero]; omega

theorem convex_rest (h : rank (2*m+1) k l≤rank (2*m+1) K l) (S : Conf) :
    Convex (between m k K l S) := by
  intro t
  rw [curl_between h,← allZero (2*m+1)]
  apply sum_mono; intro i _; omega

theorem convex_start (a : 0≤v) : Convex (cap v) := by
  intro t
  unfold curl
  by_cases z : t=0
  · subst t
    rw [negative _ (by omega)]
    simp [cap,show (0:Int)≤1 by omega,Int.sub_eq_add_neg]
    have q := backward (v/2)
    simp only [Int.sub_eq_add_neg] at q
    omega
  by_cases h : 0<t
  · have q := lap (v/2-t)
    unfold cap
    rw [if_pos (by omega),if_pos (by omega),if_pos (by omega),
        show v/2-(t-1)=v/2-t+1 by omega,show v/2-(t+1)=v/2-t-1 by omega]
    omega
  · have q := lap (v/2+t)
    rw [negative v (by omega),negative v (by omega),negative v (by omega),
        show v/2+(t-1)=v/2+t-1 by omega,show v/2+(t+1)=v/2+t+1 by omega,
        Int.mul_sub,Int.mul_add,Int.mul_one]
    omega

theorem choose (p : Shadow A d u f) (a : y≤d) (g : 0≤A d)
    (c1 : Convex A) (c2 : Convex f) (u' : 1≤curl A y) :
    ∃ z, z≤u ∧ z≤d ∧ Move f y z ∧ Convex (lower f z) ∧ ∀ t, lower A y t ≤ lower f z t := by
  obtain ⟨j,i,r,e,s⟩ := p.contact a g
  obtain ⟨z,q,b,c⟩ := p.lastHole j
  have use : z≤u := by
    by_cases t : z>u
    · have := p.occ (t:=z-1) (by omega) (by omega); omega
    omega
  have j1 : curl f j=1 := by
    have q' := p.sparse j
    have t := p.major (j-1)
    have v := p.major (j+1)
    have w := c1 j
    by_cases h : j=y
    · subst j; unfold curl at *; omega
    · have z' := s (j-1) (by omega) (by omega)
      unfold curl at *; omega
  refine ⟨z,use,by omega,⟨b,?_⟩,?_,?_⟩
  · intro t l h
    by_cases n : t<j
    · exact c _ l n
    rw [show t=j by omega]; exact j1
  · intro t; rw [lower_curl]
    by_cases v : t=z
    · have tz : curl f t=1 := by
        by_cases eq : t=j
        · rwa [eq]
        exact c t (by omega) (by omega)
      omega
    · have := c2 t; omega
  · intro t
    have z1 := p.major t
    unfold lower
    by_cases v : y≤t ∧ t<j
    · have := s t v.1 v.2; omega
    · omega

theorem separate (under : ∀ i, A i≤f i) (higher : curl f y<curl A y) : A y<f y := by
  have z := under (y-1)
  have d := under (y+1)
  unfold curl at higher; omega

theorem strict_run (under : ∀ i, A i≤f i) (c : Convex A) (a : t≤y)
    (full : ∀ i, t≤i → i≤y → curl f i≤0) (higher : 1≤curl A y) : A t<f t := by
  apply step_right (P:=fun i => A i<f i) a
  · exact separate under (by have := full y a (Int.le_refl _); omega)
  intro i q w less
  have h := under (i-1-1)
  have g := c (i-1)
  have f1 := full (i-1) (by omega) (by omega)
  unfold curl at f1 g
  rw [show i-1+1=i by omega] at f1 g
  omega

theorem major_one (p : Shadow A d u f) (change : ∀ t, B t=A t+(if y=t then 1 else 0))
    (g : 2≤curl A y) : ∀ t, B t≤f t := by
  have s := p.sparse y
  have q := separate p.major (by omega : curl f y<curl A y)
  intro t; rw [change]
  by_cases v : y=t
  · subst t; omega
  · have := p.major t; omega

theorem step_high (p : Shadow A d u f) (g : 1≤curl A y)
    (z : ∀ t, 0≤A t) : y≤d := by
  by_cases q : y≤d
  · exact q
  have h : ∀ t, d≤t → A t=0 := by
    intro t b; have v := p.major t; have w := p.roofed t; have := z t
    rw [PaidRoof.zero b] at w; omega
  unfold curl at g
  rw [h _ (by omega),h _ (by omega),h _ (by omega)] at g; omega

#print axioms convex_prefix
#print axioms convex_rest
#print axioms convex_start
#print axioms choose
#print axioms strict_run
end PaidConvex
