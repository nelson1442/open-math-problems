import PaidAbove
namespace PaidLower
open PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

theorem no_drop {U : Conf} (p : Schedule m U Q es) (h : K≤2*m+1)
    (s : Surplus m K l U Q (x+1)) (z : rank (2*m+1) k l≤rank (2*m+1) K l) :
    ray m k l U x=ray m k l U (x+1) := by
  apply PaidTerminal.ext; intro i a
  by_cases lo : Low l k i
  · have g : along m l (U i)≠x := by
      intro eq
      have q : U i=site m l (x+1-1) := by
        rw [show x+1-1=x by omega,← eq,site_inv]
      exact hole p h s a q (nest z lo)
    simp [lo]; omega
  · simp [lo]

theorem prior_small (p : Schedule m S Q es) (h : K≤2*m+1) (s : Surplus m K l S Q (x+1))
    (z : rank (2*m+1) k l≤rank (2*m+1) K l)
    (hw : k≤2*m+1) (ev : rank (2*m+1) k l=2*D m k l) (a : 0<x) (d : x≤D m k l) :
    debt m l Q x=0 ∧ debt m l Q (x-1)≤0 ∧
      ray m k l S x≤D m k l-x ∧ ray m K l S x=D m K l-x+1 := by
  have g := s.inner
  rw [show x+1-1=x by omega] at g
  have size := D_bounds m K l h
  have wide := s.span
  have t := second p.valid l a (by omega)
  have t1 := mass_ge (2*m+1) S (site m l x)
  have y := s.outer
  have c := no_drop p h s z
  have b := no_drop p h s (Int.le_refl _)
  have f := s.pop
  refine ⟨g,by omega,?_,by omega⟩
  by_cases q : x+1≤D m k l
  · have e := PaidWall.even p hw ev (x+1) (by omega) q y
      (by rw [show x+1-1=x by omega]; omega) (by rw [show x+1-1=x by omega]; omega)
    omega
  · rw [c,PaidTilt.empty p l hw (by omega)]; omega

theorem guard_pre (p : Schedule m S Q es) (h : K≤2*m+1) (sm : D m K l<m)
    (z : rank (2*m+1) k l≤rank (2*m+1) K l)
    (hit : Hit m k l S Q x) (v : debt m l Q (x-1)=0) :
    Above m K l S Q x := by
  rcases history p h sm hit.pos with r|⟨U,R,fs,q,s,y⟩
  · exact r
  obtain ⟨b,c,d,_⟩ := prior_small q h s z hit.size hit.even hit.pos hit.wide
  have t := y.mono (site m l (x-1))
  have a := hit.outer
  have w := hit.count
  have f := y.ray_fixed (x:=x) (l:=l) (by unfold debt at *; omega)
    (by unfold debt at *; omega) k
  omega

theorem guard_post (q : Schedule m U J fs)
    (r : Run m U J S Q) (h : K≤2*m+1) (sm : D m K l<m)
    (z : rank (2*m+1) k l≤rank (2*m+1) K l)
    (hit : Hit m k l S Q x) (v : debt m l J (x-1)=debt m l Q (x-1))
    (w : debt m l J x=1) : Above m K l S Q x := by
  have start : Above m K l U J x := by
    rcases history q h sm hit.pos with u|⟨_,_,_,_,s,y⟩
    · exact u
    have f := s.inner
    rw [show x+1-1=x by omega] at f
    have c := y.mono (site m l x)
    unfold debt at *; omega
  rcases run_above r h sm hit.pos start with u|⟨_,Z,R,es,p,s,i,j⟩
  · exact u
  have t := i.mono (site m l (x-1))
  have y := j.mono (site m l (x-1))
  obtain ⟨b,_,d,_⟩ := prior_small p h s z hit.size hit.even hit.pos hit.wide
  have a := hit.outer
  have c := hit.count
  have f := j.ray_fixed (x:=x) (l:=l) (by unfold debt at *; omega)
    (by unfold debt at *; omega) k
  omega

/-- A complete first exterior at maximal occupied rank d leaves
    at most one selected chip at the origin. -/
theorem one (p : Schedule m S Q es) (h : K≤2*m+1) (d : 1≤D m K l)
    (u : debt m l Q 0=0) (v : debt m l Q 1=0) (g : ray m K l S 1=D m K l) :
    ray m K l S 0≤D m K l+1 := by
  have y := capacity p l h (x:=1) (by omega) d
    (by rw [show (1:Int)-1=0 by omega]; omega) (by omega)
  have a : H m K l S Q 0=0 := by rw [show (1:Int)-1=0 by omega] at y; omega
  have y' := bounded p l h (-1)
  have up := (diamond (rank_ok _ _ l h).1 (-1)).1
  have z := PaidEnvelope.slope m K l S 0
  have eq := roof_up (D m K l) 0
  rw [show (0:Int)-1= -1 by omega] at z eq
  unfold H at a; unfold D roof at *; omega

theorem no_supply (r : Run m S Q T R) (h : K≤2*m+1) (d : 1≤D m K l)
    (z : rank (2*m+1) k l≤rank (2*m+1) K l)
    (a : debt m l Q 0=0) (b : debt m l Q 1=0)
    (c : debt m l R 0= -1) (i : debt m l R 1=0) (g : ray m K l S 1=D m K l) :
    ray m k l T 1=ray m k l S 1 := by
  induction r with
  | nil => rfl
  | @cons S Q es X T R e q u _ _ tr ih =>
    have n := tr.mono (site m l 1)
    have ne : e.site≠site m l 1 := by
      intro eq; rw [eq] at n; unfold debt drop at *; omega
    by_cases eq : e.site=site m l 0
    · have leg : Legal (2*m+1) (site m l 0) S X e.low e.high := by rw [← eq]; exact u
      have lo : ¬Low l k (outer l e.low e.high) := by
        intro y
        have v := one q h d a b g
        have eq1 := right_le leg K
        have eq2 := flux leg K 1
        simp [bit,nest z y] at eq1 eq2
        omega
      rw [tr.ray_fixed (l:=l) (x:=1) (by unfold debt drop at *; omega)
        (by rw [show (1:Int)-1=0 by omega]; unfold debt drop at *; omega) k]
      rw [flux leg]; simp [bit,lo]
    · have nf : e.site≠site m l (1-1) := by simpa using eq
      rw [ih (by unfold debt drop at *; omega) (by unfold debt drop at *; omega) c i
        (by rw [PaidIncoming.away u K nf ne]; exact g)]
      exact PaidIncoming.away u k nf ne

#print axioms prior_small
#print axioms guard_pre
#print axioms guard_post
#print axioms no_supply
end PaidLower
