import PaidDry
namespace PaidEven
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry
open PaidProfile (bit)
open scoped Classical

structure Hit (m k : Nat) (l : Bool) (S : Conf) (Q : Clock) (x : Int) : Prop where
  size : k≤2*m+1
  even : rank (2*m+1) k l=2*D m k l
  pos : 0<x
  wide : x≤D m k l
  inner : -1≤debt m l Q (x-1) ∧ debt m l Q (x-1)≤0
  outer : debt m l Q x=0
  count : ray m k l S x=D m k l-x+1

variable {m k K : Nat} {S T : Conf} {l : Bool}
  {t d y x r e : Int} {Q R : Clock} {es fs : List Event} {C : Track} {z : Point}

theorem from_record (p : Chain m C) (a : occurs m C z) (h : ¬isC m C z)
    (v : Record m C z k) :
    Hit m k z.left (snap C z) (C (ht z)).rem ((m:Int)-z.r+1) := by
  obtain ⟨y,w⟩ := clocks p a
  obtain ⟨i,_,_⟩ := radius_bounds a
  obtain ⟨r,g,b⟩ := v
  rw [bit,if_neg h] at w
  unfold margin at b
  rw [bit,if_neg h,identified] at b
  rw [identified] at g
  unfold bit at y
  exact ⟨r,by unfold D; omega,i,by unfold D; omega,by omega,w,by unfold D; omega⟩

theorem rise {f : Pot} (len : x≤d)
    (lc : ∀ t, x≤t → t<d → f (t-1)+f (t+1)≤2*f t)
    (inc : f x-f (x-1)≤1) (pos : 0≤f d) : x-d≤f x := by
  let B (i : Int) := f i-f (i-1)≤1 ∧ f i≤f x+(i-x)
  have b := step_left (P:=B) len (by unfold B; omega) (by
    intro i u w ih; have := lc i u w
    unfold B at *
    rw [show i+1-1=i by omega]; omega)
  unfold B at b; omega

theorem Hit.wet (h : Hit m k l S Q x) (p : Schedule m S Q es) :
    roof (D m k l-1) (x-1)<P m k l S (x-1) := by
  obtain ⟨size,_,i,b,g,w,c⟩ := h
  have z := slope_H m k l S Q b
  have t : 0≤H m k l S Q (D m k l) := by
    have positive := outward_debt p.valid l (by omega) b (by omega)
    have nz := nonneg m k l S (D m k l)
    unfold H; rw [tri_base _ (by omega)]; omega
  have v := rise b (fun _ _ _ => concave p.valid l size (by omega) (by omega))
    (by omega) t
  have q := PaidEnvelope.slope m k l S x
  unfold H at v
  unfold roof; rw [show D m k l-1-(x-1)=D m k l-x by omega]; omega

theorem Hit.fixed (h : Hit m k l S Q x) (p : Reach m K l x S Q T R) : Hit m k l T R x := by
  obtain ⟨size,a,i,b,g,w,c⟩ := h
  obtain ⟨v,z⟩ := PaidDry.fixed p (Int.le_refl _) k
  have u := (PaidDry.fixed p (t:=x-1) (by omega) k).2
  exact ⟨size,a,i,b,by omega,by omega,by omega⟩

theorem Hit.suppress (h : Hit m k l S Q x) (p : Schedule m S Q es) (r : K≤2*m+1)
    (ev : rank (2*m+1) K l=2*D m K l) (lt : D m k l<D m K l) :
    Dry m K l S x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨T,R,_,reach,q,w⟩ := witness p r bad
  have sat := (h.fixed reach).wet q
  have ea := h.even
  obtain ⟨u,f,s⟩ := establish q (PaidErase.scheme (D m k l) (D m K l))
    (by omega : rank (2*m+1) k l≤rank (2*m+1) K l)
    (PaidErase.start h.size r ea ev lt)
  have top : u≤D m k l := by
    by_cases z : D m k l<u
    · have y : f (D m k l-1)=0 := by
        have v := s.ready.strict (D m k l-1) (by omega)
        rw [up, PaidRoof.zero (d:=D m k l-1) (by omega)] at v
        have c := s.ready.major (D m k l-1)
        have n := nonneg m k l T (D m k l-1); omega
      let d := D m k l-1
      have ff : f (d+1)=0 := by
        have f1 := s.ready.roofed (d+1)
        rw [PaidRoof.zero (by unfold d; omega)] at f1
        have g := s.ready.major (d+1)
        have n := nonneg m k l T (d+1); omega
      have g : ∀ t, t≤d → f t≤roof d t := by
        intro t a
        let B (i : Int) := f i≤roof d i ∧ f i-roof d i≤f (i+1)-roof d (i+1)
        have z := step_right (P:=B) a (by
          unfold B; rw [ff, PaidRoof.zero (d:=d) (t:=d) (by omega), PaidRoof.zero (by omega)]
          unfold d at *; omega) (by
          intro i l r b
          have x := bend d i; rw [if_pos r] at x
          have a := s.ready.sparse i
          unfold B at *; rw [show i-1+1=i by omega]
          unfold curl at *; omega)
        exact z.1
      have j := h.wide
      have c := g (x-1) (by unfold d; omega)
      have n := s.ready.major (x-1)
      unfold d at *; omega
    omega
  have fence := s.holds top (D m K l-1)
  unfold between PaidErase.erase at fence
  rw [PaidRoof.zero (by omega),show max (u-(D m K l-1)) 0=0 by omega] at fence
  have v := s.ready.major (D m K l-1)
  omega

#print axioms from_record
#print axioms Hit.wet
#print axioms Hit.suppress
end PaidEven
