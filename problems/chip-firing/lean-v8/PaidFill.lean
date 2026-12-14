import PaidCharge
namespace PaidFill
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence
open PaidTerminal (total minus plus allZero)
open scoped Classical

/-- Protected region: only selected labels fire strictly beyond x.
    Every extension has a new normalized schedule at the same clock. -/
inductive Reach (m k : Nat) (l : Bool) (x : Int) :
    Conf → Clock → Conf → Clock → Prop where
  | root {S Q} : Reach m k l x S Q S Q
  | next {S Q X R T a b y es} :
      Reach m k l x S Q X R → Schedule m X R es →
      Legal (2*m+1) (site m l y) X T a b → x<y → Low l k a → Low l k b →
      Reach m k l x S Q T (drop R (site m l y))

def fuel (m : Nat) (Q : Clock) := (total (2*m+1) (fun i => Q i)).toNat

variable {m k K a b i n : Nat} {S T X : Conf} {l : Bool}
  {t d j y r x v u z e : Int} {Q R : Clock} {es fs : List Event}

theorem count_down (p : Valid m S Q) (u : Legal (2*m+1) j S T a b) :
    fuel m (drop Q j)<fuel m Q := by
  have g := (p.needed u).2
  unfold width at g
  have h : total (2*m+1) (fun i : Nat => drop Q j i)=total (2*m+1) (fun i => Q i)-1 := by
    have x : (j.toNat:Int)=j := by omega
    have w := minus (2*m+1) (fun i : Nat => Q i) (spike j.toNat 1)
    rw [one,if_pos (by omega)] at w
    rw [← w]
    apply PaidTerminal.ext
    intro i _
    unfold drop spike; omega
  have z : 0≤total (2*m+1) (fun i : Nat => drop Q j i) := by
    rw [← allZero (2*m+1)]
    apply sum_mono
    intro i _
    exact (p.step u).lo i
  unfold fuel; omega

theorem add (p : Schedule m S Q es) (u : Legal (2*m+1) j S T a b) :
    ∃ fs, Schedule m T (drop Q j) fs := by
  let shot : Shot := ⟨j,a,b⟩
  obtain ⟨t,e,v⟩ := chooseTick p shot
  obtain ⟨fs,q,_⟩ := p.insert ⟨shot,t⟩ u e v
  exact ⟨fs,q⟩

theorem positive {P : Nat → Prop} [DecidablePred P] (g : 0<crowd P n S j) :
    ∃ i, i<n ∧ P i ∧ S i=j := by
  apply Classical.byContradiction
  intro no
  have q : crowd P n S j≤0 := by
    apply PaidTerminal.sum_nonpos
    intro i h
    have w : ¬(P i ∧ S i=j) := fun e => no ⟨i,h,e⟩
    simp [w]
  omega

theorem shoot (g : 1<curl (P m k l S) y) :
    ∃ T a b, Legal (2*m+1) (site m l y) S T a b ∧ Low l k a ∧ Low l k b := by
  unfold curl at g
  rw [folded] at g
  obtain ⟨i,j,v,w⟩ := positive (P:=Low l k) (n:=2*m+1) (S:=S) (j:=site m l y)
    (by unfold crowd; omega)
  have q : ∃ t, t<2*m+1 ∧ Low l k t ∧ S t=site m l y ∧ t≠i := by
    apply Classical.byContradiction
    intro no
    have u : crowd (Low l k) (2*m+1) S (site m l y)≤total (2*m+1) (spike i 1) := by
      apply sum_mono
      intro t h
      by_cases z : t=i
      · subst t; simp [spike,v,w]
      · have e : ¬(Low l k t ∧ S t=site m l y) := fun e => no ⟨t,h,e.1,e.2,z⟩
        simp [e,spike,z]
    rw [one,if_pos j] at u
    unfold crowd at u; omega
  obtain ⟨t,h,o,c,d⟩ := q
  let fire (a b : Nat) (i : Nat) := if i=a then site m l y-1 else if i=b then site m l y+1 else S i
  by_cases z : t<i
  · exact ⟨fire t i,t,i,⟨z,j,c,w,fun _ _ => rfl⟩,o,v⟩
  exact ⟨fire i t,i,t,⟨by omega,h,w,c,fun _ _ => rfl⟩,v,o⟩

theorem fill (p : Schedule m S Q es) (k : Nat) (l : Bool) (x : Int) :
    ∃ T R fs, Reach m k l x S Q T R ∧ Schedule m T R fs ∧
      ∀ y, x<y → curl (P m k l T) y≤1 := by
  suffices ∀ c : Nat, fuel m Q≤c → ∃ T R fs, Reach m k l x S Q T R ∧ Schedule m T R fs ∧
      ∀ y, x<y → curl (P m k l T) y≤1 from this _ (Nat.le_refl _)
  intro c
  induction c generalizing S Q es with
  | zero =>
    intro e; refine ⟨_,_,_,.root,p,?_⟩
    intro y v
    by_cases g : 1<curl (P m k l S) y
    · obtain ⟨_,_,_,u,_,_⟩ := shoot g
      have := count_down p.valid u; omega
    omega
  | succ c ih =>
    intro e
    by_cases g : ∃ y, x<y ∧ 1<curl (P m k l S) y
    · obtain ⟨y,b,w⟩ := g
      obtain ⟨X,i,j,a,o,t⟩ := shoot w
      obtain ⟨bs,r⟩ := add p a
      have := count_down p.valid a
      obtain ⟨T,R,fs,reach,s,last⟩ := ih r (by omega)
      refine ⟨T,R,fs,?_,s,last⟩
      have start : Reach m k l x S Q X (drop Q (site m l y)) := .next .root p a b o t
      clear s last
      induction reach with
      | root => exact start
      | next _ q move lo u v ih => exact .next ih q move lo u v
    · exact ⟨_,_,_,.root,p,fun y h => by
        by_cases z : 1<curl (P m k l S) y
        · exact (g ⟨y,h,z⟩).elim
        omega⟩

#print axioms count_down
#print axioms shoot
#print axioms fill
end PaidFill
