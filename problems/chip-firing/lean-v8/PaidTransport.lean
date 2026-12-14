import PaidSpan
namespace PaidTransport
open PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

def Middle (m k : Nat) (l : Bool) : Prop :=
  k≤2*m+1 ∧ rank (2*m+1) k l=2*D m k l ∧ D m k l<m

def Safe (m k : Nat) (l : Bool) (C : Track) (r : Int) : Prop :=
  Dry m k l (C r).pos ((m:Int)-r)

theorem arm_site (m : Nat) (r : Int) (l : Bool) :
    exterior m r l=site m l ((m:Int)-r+1) := by
  unfold exterior A B site; cases l <;> simp <;> omega

theorem advance (u : Chain m C) (lo : 0<r) (hi : r≤m) (l : Bool) :
    ∃ a, Interval m r (C r) a (C (r-1)) ∧
      (C r).rem (site m l ((m:Int)-r))=r ∧
      a.rem (site m l ((m:Int)-r))=r-1 ∧
      (C (r-1)).rem (site m l ((m:Int)-r))=r-1 ∧
      (C (r-1)).rem (site m l ((m:Int)-r+1))=r-1 ∧
      a.rem (site m l ((m:Int)-r+1))=(C r).rem (site m l ((m:Int)-r+1)) ∧
      ((C r).rem (site m l ((m:Int)-r+1))=r ∨
        (C r).rem (site m l ((m:Int)-r+1))=r-1) := by
  obtain ⟨a,z⟩ := u.step r lo hi
  have i : width m (site m l ((m:Int)-r))=r := by rw [site_shape _ _ (by omega)]; omega
  have j : width m (site m l ((m:Int)-r+1))=r-1 := by rw [site_shape _ _ (by omega)]; omega
  obtain ⟨y,t⟩ := geometry z.enter z.exit z.wave z.batch hi
  obtain ⟨s,d⟩ := y (site m l ((m:Int)-r)) (by omega)
  exact ⟨a,z,s,d,Cut.ready z.exit (by omega),Cut.ready z.exit (by omega),t _ j⟩

theorem deliver (u : Chain m C) (lo : 0<r) (hi : r<m) (h : Middle m k l)
    (a : Safe m k l C r) (w : pending m C r l) :
    Dry m k l (C (r-1)).pos ((m:Int)-r) := by
  obtain ⟨y,z,i,j,d,_,t,_⟩ := advance u lo (by omega) l
  unfold pending at w; rw [arm_site] at w
  have q := (of_slice z.wave).pending h.1
    ⟨h.2.1,h.2.2,show 1≤(m:Int)-r by omega⟩ (by omega) (by omega) (by omega)
    (by omega) (by omega) a
  exact (of_slice z.batch).dry (by omega) q

theorem complete (u : Chain m C) (lo : 0<r) (hi : r≤m)
    (a : Dry m k l (C r).pos ((m:Int)-r+1)) (w : ¬pending m C r l) :
    Safe m k l C (r-1) := by
  obtain ⟨_,z,_,_,_,d,_,t⟩ := advance u lo hi l
  unfold pending at w; rw [arm_site] at w
  unfold Safe
  rw [show (m:Int)-(r-1)=m-r+1 by omega]
  exact (of_interval z).dry (by omega) a

theorem travel (u : Chain m C) (lo : 0≤t) (ord : t≤r) (hi : r<m)
    (h : Middle m k l) (a : Safe m k l C r) : Safe m k l C t := by
  apply step_right (P:=fun j => Safe m k l C j) ord a
  intro j d b g
  by_cases v : pending m C j l
  · exact (deliver u (by omega) (by omega) h g v).weaker (by omega)
  · apply complete u (by omega) (by omega) _ v
    exact Dry.weaker g (by omega)

theorem avoid (u : Chain m C) (t : occurs m C f) (b : ¬isC m C f) (v : Record m C f k)
    (h : Middle m k f.left) (a : Safe m k f.left C r) (hi : r<m) (late : f.r≤r) :
    False := by
  have x := travel u (by have := t.1; omega) late hi h a
  obtain ⟨_,lo,z⟩ := radius_bounds t
  have q := (from_record u t b v).wet (u.cut lo z).schedule
  unfold snap ht at q
  rw [show (m:Int)-f.r+1-1=m-f.r by omega] at q
  by_cases g : f.post=true
  · rw [if_pos g] at q
    have w := t.2.2
    rw [if_pos g] at w
    have l := deliver u t.1 (by omega) h x (by rcases w with y|y; omega; exact y)
    have c := l _ (Int.le_refl _)
    omega
  · rw [if_neg g] at q
    have c := x _ (Int.le_refl _)
    omega

theorem suppress_later (u : Chain m C) (t : occurs m C e) (b : ¬isC m C e) (v : Record m C e k)
    (h : Middle m K e.left) (lt : D m k e.left<D m K e.left) :
    Safe m K e.left C (e.r-1) := by
  obtain ⟨_,lo,z⟩ := radius_bounds t
  have q := (from_record u t b v).suppress (u.cut lo z).schedule h.1 h.2.1 lt
  unfold snap ht at q
  by_cases g : e.post=true
  · rw [if_pos g] at q
    unfold Safe; rw [show (m:Int)-(e.r-1)=m-e.r+1 by omega]; exact q
  · rw [if_neg g] at q
    exact complete u t.1 t.2.1 q (by intro w; exact b ⟨by simpa using g,w⟩)

theorem both_even (u : Chain m C) (s : occurs m C e) (t : occurs m C f)
    (b : ¬isC m C e) (d : ¬isC m C f) (side : e.left=f.left) (ord : time f<time e)
    (z : Record m C e k) (v : Record m C f K) (small : D m K f.left<m) :
    rank (2*m+1) K f.left≤rank (2*m+1) k e.left := by
  have w := (from_record u t d v).even
  have y := (from_record u s b z).even
  by_cases lt : D m k e.left<D m K f.left
  · have h : Middle m K f.left := ⟨v.1,w,small⟩
    rw [← side] at lt h
    have a := suppress_later u s b z h lt
    rw [side] at a h
    have q := s.2.1
    have c := t.2.2
    have r : f.r≤e.r-1 := by
      unfold time at ord
      by_cases q1 : f.post=true
      · rw [if_pos q1] at c
        by_cases q2 : e.post=true
        · rw [if_pos q1,if_pos q2] at ord; omega
        rw [if_pos q1,if_neg q2] at ord
        have ve : e.r<m := by simpa [q2] using s.2.2
        by_cases eq : f.r=e.r
        · rcases c with g|g
          · omega
          · rw [eq,← side] at g; exact (b ⟨by simpa using q2,g⟩).elim
        omega
      · rw [if_neg q1] at ord; omega
    exact (avoid u t d v h a (by omega) r).elim
  omega

#print axioms advance
#print axioms deliver
#print axioms travel
#print axioms avoid
#print axioms both_even
end PaidTransport
