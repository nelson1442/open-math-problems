import PaidLower
namespace PaidMix
open PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

theorem guard_special (p : Schedule m S Q es) (r : Run m S Q T R)
    (h : K≤2*m+1) (sm : D m K l<m)
    (z : rank (2*m+1) k l≤rank (2*m+1) K l)
    (hit : Hit m k l T R 1) (a : debt m l Q 0=0)
    (b : debt m l Q 1=0) (c : debt m l R 0= -1) :
    Above m K l T R 1 := by
  rcases history p h sm (show (0:Int)<1 by omega) with g|⟨X,U,fs,q,s,y⟩
  · rcases run_above r h sm (by omega) g with v|⟨e,_⟩
    · exact v
    · omega
  obtain ⟨d,v,e,w⟩ := prior_small q h s z hit.size hit.even hit.pos hit.wide
  have u := y.mono (site m l 0)
  rw [show (1:Int)-1=0 by omega] at v
  have j (i : Nat) := y.ray_fixed (x:=1) (l:=l) (by unfold debt at *; omega)
    (by rw [show (1:Int)-1=0 by omega]; unfold debt at *; omega) i
  have t := s.span
  have m1 := no_supply r h (by omega) z a b c hit.outer (by rw [j]; omega)
  rw [j] at m1
  have t1 := hit.count
  omega

theorem guard (u : Chain m C) (s : occurs m C e) (b : ¬isC m C e) (v : Record m C e k)
    (h : K≤2*m+1) (sm : D m K e.left<m)
    (z : rank (2*m+1) k e.left≤rank (2*m+1) K e.left) :
    Above m K e.left (C (ht e)).pos (C (ht e)).rem ((m:Int)-e.r+1) := by
  have hit := from_record u s b v
  have y := (clocks u s).1
  obtain ⟨_,lo,hi⟩ := radius_bounds s
  have q := (u.cut lo hi).schedule
  by_cases po : e.post=true
  · unfold ht at y ⊢; unfold snap ht at hit
    rw [if_pos po,bit,if_pos po] at y
    rw [if_pos po] at hit ⊢
    obtain ⟨a,w,i,j,d,_,g,r⟩ := advance u s.1 s.2.1 e.left
    by_cases pend : pending m C e.r e.left
    · rw [pending,arm_site] at pend
      obtain ⟨_,p⟩ := exists_schedule (Cut.schedule w.enter) (of_slice w.wave)
      exact guard_post p (of_slice w.batch) h sm z hit
        (by rw [show (m:Int)-e.r+1-1=m-e.r by omega]; unfold debt; omega)
        (by unfold debt; omega)
    · have eq : e.r=m := by
        have v := s.2.2
        rw [if_pos po] at v
        exact v.resolve_right pend
      rw [pending,arm_site] at pend
      rw [show (m:Int)-e.r+1=1 by omega] at hit ⊢
      rw [show (m:Int)-e.r=0 by omega] at i r y
      rw [show (0:Int)+1=1 by omega] at r
      rw [show (m:Int)-e.r+1=1 by omega] at pend
      exact guard_special (Cut.schedule w.enter) (of_interval w) h sm z hit
        (by unfold debt; omega) (by unfold debt; omega) (by simpa using y)
  · exact guard_pre q h sm z hit (by rw [y,bit,if_neg po]; omega)

theorem even_then_odd (u : Chain m C) (s : occurs m C e) (t : occurs m C f)
    (b : ¬isC m C e) (d : isC m C f) (side : e.left=f.left) (ord : time f<time e)
    (z : Record m C e k) (v : Record m C f K) :
    rank (2*m+1) K f.left≤rank (2*m+1) k e.left := by
  obtain ⟨w,_,sm⟩ := c_record u t d v
  by_cases le : rank (2*m+1) K f.left≤rank (2*m+1) k e.left
  · exact le
  rw [← side] at w sm le
  have a := guard u s b z v.1 sm (by omega)
  have fpos := t.1
  have epost := d.1
  unfold time at ord
  simp only [epost,Bool.false_eq_true,if_false] at ord
  obtain ⟨lo,_,hi⟩ := radius_bounds s
  have r := of_chain u (t:=f.r) (by omega) (by unfold ht; omega) hi
  rcases run_above r v.1 sm lo a with q|⟨k1,_⟩
  · have a1 := w.inner
    have x1 := q _ (by omega) w.span w.outer (by omega) (by omega)
    have nn := w.pop; omega
  · have e1 := (from_record u s b z).outer; omega

#print axioms guard_special
#print axioms guard
#print axioms even_then_odd
end PaidMix
