import PaidEdge
namespace PaidAbove
open PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

def Above (m k : Nat) (l : Bool) (S : Conf) (Q : Clock) (x : Int) : Prop :=
  ∀ y, x<y → y≤D m k l → debt m l Q y=1 →
    -1≤debt m l Q (y-1) → debt m l Q (y-1)≤0 → ray m k l S y≤D m k l-y+1

theorem c_record (p : Chain m C) (s : occurs m C e) (b : isC m C e) (v : Record m C e k) :
    Surplus m k e.left (C e.r).pos (C e.r).rem ((m:Int)-e.r+1) ∧
    rank (2*m+1) k e.left=2*D m k e.left+1 ∧ D m k e.left<m := by
  obtain ⟨y,w⟩ := clocks p s
  obtain ⟨z,_,_⟩ := radius_bounds s
  obtain ⟨r,g,a⟩ := v
  have post := b.1
  unfold margin at a
  rw [bit,if_pos b,identified] at a
  rw [identified] at g
  unfold snap ht at a g
  unfold ht at y w
  simp only [post,bit,b,if_true,if_false,Bool.false_eq_true,Int.neg_zero] at y w a g
  have q := (p.cut (r:=e.r) (by have := s.1; omega) s.2.1).schedule
  have low := s.1
  have high := s.2.1
  have d := full_count q e.left (x:=(m:Int)-e.r+1) (by omega) (by omega)
  have t := ray_full m k e.left (C e.r).pos ((m:Int)-e.r+1)
  have wide : (m:Int)-e.r+1≤D m k e.left := by
    by_cases ex : (m:Int)-e.r+1≤D m k e.left
    · exact ex
    have f := PaidTilt.empty q e.left r (t:=(m:Int)-e.r+1) (by omega); omega
  unfold debt at y w
  refine ⟨⟨z,wide,by unfold debt; omega,by unfold debt; omega,?_⟩,?_,?_⟩ <;> unfold D at * <;> omega

variable {a' : Event}

theorem step_above (p : Schedule m S Q es)
    (u : Legal (2*m+1) a'.site S T a'.low a'.high)
    (ad : Admits m Q es a') (b : Before a' es) (h : k≤2*m+1)
    (sm : D m k l<m) (lo : 0<x) (z : Above m k l S Q x) :
    Above m k l T (drop Q a'.site) x ∨
      (debt m l Q x=1 ∧ Surplus m k l T (drop Q a'.site) (x+1)) := by
  by_cases accepted : debt m l Q x=1 ∧ Surplus m k l T (drop Q a'.site) (x+1)
  · exact Or.inr accepted
  left
  intro y a c w v ve
  have q := Schedule.next a' p u ad b
  by_cases z' : a'.site=site m l y
  · exact PaidWall.outer_safe p u q h (by omega) c w ve z'
  by_cases eq : a'.site=site m l (y-1)
  · by_cases inner : debt m l (drop Q a'.site) (y-1)=0
    · by_cases hi : D m k l-y+1<ray m k l T y
      · have s := PaidWall.exact_surplus q h (by omega) c w inner hi
        by_cases e : y=x+1
        · subst y
          have d := inner
          rw [eq,drop_debt,if_pos rfl,show x+1-1=x by omega] at d
          exact (accepted ⟨by omega,s⟩).elim
        rw [eq] at s
        have f := inner_transfer (S:=S) (Q:=Q) (T:=T) (t:=y-1) (a:=a'.low) (b:=a'.high)
          p (by rw [← eq]; exact u) (by rw [← eq]; exact q) h (by omega)
          (by rw [show y-1+1=y by omega]; exact s)
        have g := z (y-1) (by omega) (by omega) f.1 f.2.1 f.2.2.1
        omega
      · omega
    · rw [eq,drop_debt,if_neg (by omega)] at w
      rw [eq,drop_debt,if_pos rfl] at v ve inner
      have d := z y a c (by omega) (by omega) (by omega)
      have t := PaidIncoming.bound p u ad b eq h
        (by unfold PaidFront.Eligible; unfold D at *; omega) (by omega) (by omega)
        (by unfold debt at v ve inner; omega)
        (by rw [show y-1+1=y by omega]; unfold debt at w; omega)
        (by rw [show y-1+1=y by omega]; omega)
      rw [show y-1+1=y by omega] at t
      omega
  · rw [PaidIncoming.away u k eq z']
    unfold debt drop at *
    simp only [Ne.symm eq,Ne.symm z',if_false,Int.sub_zero] at w v ve
    exact z y a c w v ve

def Prior (m k : Nat) (l : Bool) (S : Conf) (Q : Clock) (x : Int) : Prop :=
  ∃ U R fs, Schedule m U R fs ∧ Surplus m k l U R (x+1) ∧ Run m U R S Q

theorem run_above (p : Run m S Q T R) (h : k≤2*m+1) (sm : D m k l<m) (lo : 0<x)
    (z : Above m k l S Q x) :
    Above m k l T R x ∨
      (1≤debt m l Q x ∧ ∃ U J fs, Schedule m U J fs ∧ Surplus m k l U J (x+1) ∧
        Run m S Q U J ∧ Run m U J T R) := by
  induction p with
  | nil => exact Or.inl z
  | @cons S Q es X T R e q u ad b r ih =>
    have first : Run m S Q X (drop Q e.site) := .cons e q u ad b .nil
    rcases step_above q u ad b h sm lo z with v|⟨t,g⟩
    · rcases ih v with w|⟨d,A,L,fs,o,s,i,j⟩
      · exact Or.inl w
      · exact Or.inr ⟨by unfold debt drop at *; omega,A,L,fs,o,s,first.trans i,j⟩
    · exact Or.inr ⟨by omega,X,_,_,Schedule.next e q u ad b,g,first,r⟩

theorem history (p : Schedule m S Q es) (h : k≤2*m+1) (sm : D m k l<m) (lo : 0<x) :
    Above m k l S Q x ∨ Prior m k l S Q x := by
  induction p with
  | start => exact Or.inl (fun y a => PaidWall.initial_wall _ _ _ y (by omega))
  | next e q u ad b ih =>
    rcases ih with z|⟨U,R,fs,d,w,v⟩
    · rcases step_above q u ad b h sm lo z with g|⟨_,w⟩
      · exact Or.inl g
      · exact Or.inr ⟨_,_,_,Schedule.next e q u ad b,w,.nil⟩
    · exact Or.inr ⟨U,R,fs,d,w,v.trans (.cons e q u ad b .nil)⟩

#print axioms c_record
#print axioms run_above
#print axioms history
end PaidAbove
