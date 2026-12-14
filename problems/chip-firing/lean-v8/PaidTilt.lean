import PaidEnvelope
namespace PaidTilt
open PaidArm PaidEnvelope PaidPhysical PaidMass PaidTerminal PaidSwitch PaidGeometry PaidSlice
variable {m n k x y : Nat} {S T : Conf} {l : Bool} {t u v j a b : Int}
  {Q : Clock} {es : List Event}

theorem max_delta (z t : Int) : max (z-1-t) 0 + max (z+1-t) 0 - 2*max (z-t) 0 =
    if z=t then 1 else 0 := by omega

theorem change (p : Legal (2*m+1) j S T x y) (k : Nat) (l : Bool) (t : Int) :
    P m k l T t = P m k l S t +
     (credit m k l T t x-credit m k l S t x) +
     (credit m k l T t y-credit m k l S t y) := by
  have xn := Nat.lt_trans p.lt p.bound
  have yn := p.bound
  have xy := p.lt
  unfold P
  suffices a : total (2*m+1) (credit m k l T t) =
      total (2*m+1) (fun i => (credit m k l S t i +
          spike x (credit m k l T t x-credit m k l S t x) i) +
          spike y (credit m k l T t y-credit m k l S t y) i) by
    rw [a,plus,plus,one,one,if_pos xn,if_pos yn]
  apply PaidTerminal.ext
  intro i hi
  by_cases z : i=x
  · subst i; simp only [spike,if_true,if_neg (show x≠y by omega)]; omega
  by_cases z' : i=y
  · subst i; simp only [spike,if_true,if_neg z]; omega
  · simp [spike,credit,p.move i hi,z,z']

theorem increase (p : Legal (2*m+1) j S T x y) (k : Nat) (l : Bool) (t : Int) :
    P m k l T t≤P m k l S t ∨
      (j=site m l t ∧ Low l k x ∧ Low l k y ∧ P m k l T t=P m k l S t+1) := by
  have xy := p.lt
  have xn := Nat.lt_trans xy p.bound
  have xs : T x=j-1 := by rw [p.move x xn, if_pos rfl]
  have ys : T y=j+1 := by rw [p.move y p.bound,if_neg (show y≠x by omega),if_pos rfl]
  rw [change p k l t]
  unfold credit
  rw [xs,ys,p.l,p.r]
  cases l <;> simp only [site,along,Low,Bool.false_eq_true,if_true,if_false]
  all_goals omega

theorem crowded (p : Legal (2*m+1) j S T x y) (eq : j=site m l t)
    (a : Low l k x) (b : Low l k y) :
    2 ≤ P m k l S (t-1)+P m k l S (t+1)-2*P m k l S t := by
  have xy := p.lt
  have yn := p.bound
  have xn := Nat.lt_trans xy yn
  rw [folded]
  have r : total (2*m+1) (fun i => spike x 1 i + spike y 1 i) ≤
       total (2*m+1) (fun i => if Low l k i ∧ S i=site m l t then 1 else 0) := by
    apply sum_mono
    intro i _
    by_cases h : i=x
    · subst i; simp [spike,p.l,a,eq,show x≠y by omega]
    by_cases g : i=y
    · subst i; simp [spike,p.r,b,eq,h]
    · simp only [spike,h,g,if_false]; omega
  rw [plus,one,one,if_pos yn,if_pos xn] at r
  exact r

theorem rank_ok (n k : Nat) (l : Bool) (h : k≤n) : 0≤rank n k l ∧ rank n k l≤n := by
  unfold rank; omega

theorem carry (p : Legal (2*m+1) j S T x y) (h : k≤2*m+1)
    (q : ∀ t, P m k l S t≤cap (rank (2*m+1) k l) t) :
    ∀ t, P m k l T t ≤ cap (rank (2*m+1) k l) t := by
  intro t
  have z := q t
  rcases increase p k l t with b|⟨w,u,v,r⟩
  · omega
  have i := crowded p w u v
  have c := at_most_one _ t (rank_ok _ _ l h).1
  have x' := q (t-1)
  have y' := q (t+1)
  omega

/-- The selected prefix bound for all legal histories, not only sorted
    schedules, and for both orientations. -/
theorem bound {xs} (q : Path m S xs) (l : Bool) (h : k≤2*m+1) :
    ∀ t, P m k l S t ≤ cap (rank (2*m+1) k l) t := by
  induction q with
  | start => exact fun t => origin _ _ _ t h
  | next _ _ p ih => exact carry p h ih

theorem bounded (q : Schedule m S Q es) (l : Bool) (h : k≤2*m+1) :
    ∀ t, P m k l S t ≤ cap (rank (2*m+1) k l) t := by
  induction q with
  | start => exact fun t => origin _ _ _ t h
  | next _ _ p _ _ ih => exact carry p h ih

theorem nonneg (m k : Nat) (l : Bool) (S : Conf) (t : Int) : 0≤P m k l S t := by
  rw [← allZero (2*m+1)]
  apply sum_mono
  intro i _
  unfold credit; omega

theorem head (q : Schedule m S Q es) (l : Bool) (h : k≤2*m+1)
    (a : D m k l≤t) : P m k l S t=0 := by
  have v := bounded q l h t
  have u := (rank_ok _ _ l h).1
  unfold D at a
  rw [PaidEnvelope.cap,if_pos (by omega),tri_base _ (by omega)] at v
  have z := nonneg m k l S t; omega

theorem empty (q : Schedule m S Q es) (l : Bool) (h : k≤2*m+1)
    (a : D m k l<t) : ray m k l S t=0 := by
  rw [← PaidEnvelope.slope,head q l h (by omega),head q l h (by omega)]
  omega

theorem identified (m : Nat) (C : PaidChain.Track) (e : Point) (k : Nat) :
    amount m C e k=ray m k e.left (snap C e) ((m:Int)-e.r+1) := by
  unfold amount population ray
  apply PaidTerminal.ext
  intro i _
  unfold outward Low along PaidArm.gap A B
  cases e.left <;> simp <;> omega

#print axioms carry
#print axioms bound
#print axioms bounded
#print axioms empty
#print axioms identified
end PaidTilt
