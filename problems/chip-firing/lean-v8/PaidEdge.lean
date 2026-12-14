import PaidTransport
namespace PaidEdge
open PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

theorem endpoint (w : Run m S Q T R) (x : Int) (l : Bool) (h : rank (2*m+1) k l=2*(m:Int))
    (y : R (site m l (x-1))=Q (site m l (x-1))) :
    ray m k l T x=ray m k l S x+R (site m l x)-Q (site m l x) := by
  induction w with
  | nil => omega
  | @cons S Q es X T R e _ u _ _ r ih =>
    have g := r.mono (site m l (x-1))
    have ne : e.site≠site m l (x-1) := by intro a; rw [a] at g; unfold drop at g; omega
    rw [ih (by unfold drop; omega)]
    by_cases eq : e.site=site m l x
    · have low : Low l k (inner l e.low e.high) := by
        have a := u.lt
        have b := u.bound
        cases l <;> simp [Low,rank,inner] at h ⊢ <;> omega
      rw [flux (m:=m) (a:=e.low) (b:=e.high) (l:=l) (t:=x) (S:=S) (T:=X)
        (by rw [← eq]; exact u)]
      simp only [bit,low,and_true,if_pos rfl]
      rw [eq]; simp [drop,show x≠x-1 by omega]; omega
    · rw [PaidIncoming.away u k ne eq]
      unfold drop; omega

theorem ray_full (m k : Nat) (l : Bool) (S : Conf) (x : Int) :
    ray m k l S x≤full m l S x := by
  apply sum_mono
  intro i _; omega

theorem exists_schedule (q : Schedule m S Q es) (w : Run m S Q T R) :
    ∃ fs, Schedule m T R fs := by
  induction w generalizing es with
  | nil => exact ⟨es,q⟩
  | cons e p u a b _ ih => exact ih (Schedule.next e p u a b)

theorem middle (u : Chain m C) (s : occurs m C e) (v : Record m C e k)
    (b : ¬isC m C e) (a : e.r<m ∨ pending m C e.r e.left) :
    Middle m k e.left := by
  have z := from_record u s b v
  have ev := z.even
  refine ⟨v.1,ev,?_⟩
  have hm := D_bounds m k e.left v.1
  by_cases bad : D m k e.left=m
  · have top : rank (2*m+1) k e.left=2*(m:Int) := by omega
    obtain ⟨t,w,i,j,y,f,r,g⟩ := advance u s.1 s.2.1 e.left
    have p := z.count
    unfold snap ht at p
    have l := s.1; have mv := s.2.1
    by_cases post : e.post=true
    · rw [if_pos post] at p
      have pend : pending m C e.r e.left := by
        have h := s.2.2
        rw [if_pos post] at h
        rcases a with d|d
        · rcases h with aa|aa; omega; exact aa
        · exact d
      rw [pending,arm_site] at pend
      obtain ⟨_,q⟩ := exists_schedule (Cut.schedule w.enter) (of_slice w.wave)
      have qq := PaidWall.even q v.1 ev ((m:Int)-e.r+1) (by omega) (by omega)
        (by unfold debt; omega) (by unfold debt; rw [show (m:Int)-e.r+1-1=m-e.r by omega]; omega)
        (by unfold debt; rw [show (m:Int)-e.r+1-1=m-e.r by omega]; omega)
      have y1 := endpoint (of_slice w.batch) ((m:Int)-e.r+1) e.left top
        (by rw [show (m:Int)-e.r+1-1=m-e.r by omega]; omega)
      omega
    · rw [if_neg post] at p
      have ne : ¬pending m C e.r e.left := fun t => b ⟨by simpa using post,t⟩
      rw [pending,arm_site] at ne
      have t1 := full_count (Cut.schedule w.enter) e.left (x:=(m:Int)-e.r+1) (by omega) (by omega)
      rw [show (m:Int)-e.r+1-1=m-e.r by omega] at t1
      have y1 := ray_full m k e.left (C e.r).pos ((m:Int)-e.r+1)
      omega
  · omega

theorem both (u : Chain m C) (s : occurs m C e) (t : occurs m C f)
    (b : ¬isC m C e) (d : ¬isC m C f) (side : e.left=f.left) (ord : time f<time e)
    (z : Record m C e k) (v : Record m C f K) :
    rank (2*m+1) K f.left≤rank (2*m+1) k e.left := by
  apply both_even u s t b d side ord z v
  have lt : f.r<m := by
    have hi := s.2.1
    unfold time at ord
    by_cases h : e.post=true
    · rw [if_pos h] at ord; omega
    · have a := s.2.2; rw [if_neg h] at a; omega
  exact (middle u t v d (Or.inl lt)).2.2

#print axioms endpoint
#print axioms middle
#print axioms both
end PaidEdge
