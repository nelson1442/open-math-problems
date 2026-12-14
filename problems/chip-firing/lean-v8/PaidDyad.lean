import PaidShadow
namespace PaidDyad
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidSwitch PaidGeometry PaidCurve
  PaidPlateau PaidFlux PaidRoof PaidShadow
open PaidTerminal (total minus plus)
open scoped Classical

def between (m k K : Nat) (l : Bool) (S : Conf) : Pot :=
  fun t => P m K l S t-P m k l S t

def crowd (P : Nat → Prop) [DecidablePred P] (n : Nat) (S : Conf) (j : Int) :=
  total n (fun i => if P i ∧ S i=j then 1 else 0)

inductive Motion (y : Int) (A B V W : Pot) : Prop where
  | rest : (∀ t, V t=A t) → (∀ t, W t≤B t) → Motion y A B V W
  | aa : (∀ t, V t=A t+(if y=t then 1 else 0)) → 2≤curl A y →
         (∀ t, W t=B t) → Motion y A B V W
  | bb : (∀ t, V t=A t) → 2≤curl B y →
         (∀ t, W t=B t+(if y=t then 1 else 0)) → Motion y A B V W
  | mixed : V=lower A y → 1≤curl A y →
        ((∀ t, W t=B t) ∨ (1≤curl B y ∧ ∀ t, W t=B t+(if t≤y then 1 else 0))) →
        Motion y A B V W

variable {m k K x a b i n : Nat} {S T : Conf} {l : Bool} {t j y : Int}

theorem nest (h : rank n k l≤rank n K l) (a : Low l k x) : Low l K x := by
  cases l <;> simp [Low,rank] at * <;> omega

theorem curl_between (h : rank (2*m+1) k l≤rank (2*m+1) K l) (S : Conf) (t : Int) :
    curl (between m k K l S) t =
    crowd (fun i => Low l K i ∧ ¬Low l k i) (2*m+1) S (site m l t) := by
  unfold curl between crowd
  have eq : P m K l S (t-1)-P m k l S (t-1)+(P m K l S (t+1)-P m k l S (t+1))-
       2*(P m K l S t-P m k l S t) =
      (P m K l S (t-1)+P m K l S (t+1)-2*P m K l S t)-
      (P m k l S (t-1)+P m k l S (t+1)-2*P m k l S t) := by omega
  rw [eq,folded,folded,← minus]
  apply PaidTerminal.ext
  intro i _
  by_cases g : Low l k i
  · simp [g,nest h g]
  · simp [g]

theorem crowd_one {p : Nat → Prop} [DecidablePred p]
    (a : i<n) (b : p i) (s : S i=j) : 1≤crowd p n S j := by
  have w : total n (spike i 1)≤crowd p n S j := by
    apply sum_mono
    intro y _
    by_cases e : y=i
    · subst y; simp [spike,s,b]
    · simp only [spike,e,if_false]; omega
  rwa [one,if_pos a] at w

theorem crowd_pair {p : Nat → Prop} [DecidablePred p] (u : Legal n j S T a b) (l : Bool)
    (c : p (inner l a b)) (d : p (outer l a b)) : 2≤crowd p n S j := by
  obtain ⟨z,w,r⟩ := picked u l
  have y : total n (fun i => spike (inner l a b) 1 i + spike (outer l a b) 1 i)≤crowd p n S j := by
    apply sum_mono
    intro i _
    by_cases e : i=inner l a b
    · subst i; simp [spike,r,z,c]
    by_cases e' : i=outer l a b
    · subst i; simp [spike,e,w,d]
    · simp only [spike,e,e',if_false]; omega
  rw [plus,one,one,if_pos (in_bound u l),if_pos (out_bound u l)] at y
  exact y

theorem delta (u : Legal (2*m+1) (site m l y) S T a b) (k : Nat) (t : Int) :
    P m k l T t=P m k l S t-
       (if Low l k (inner l a b) ∧ t<y then 1 else 0)+
       (if Low l k (outer l a b) ∧ t≤y then 1 else 0) := by
  rw [change u k l t]
  have xy := u.lt
  have x := u.move a (by have := u.bound; omega)
  have z := u.move b u.bound
  rw [if_pos rfl] at x
  rw [if_neg (show b≠a by omega),if_pos rfl] at z
  unfold credit
  rw [x,z,u.l,u.r]
  cases l <;> simp only [site,inner,outer,along,Low,Bool.false_eq_true,if_true,if_false] <;> omega

theorem show_step (u : Legal (2*m+1) (site m l y) S T a b)
    (h : rank (2*m+1) k l≤rank (2*m+1) K l) :
    Motion y (P m k l S) (between m k K l S) (P m k l T) (between m k K l T) := by
  by_cases g : Low l k (outer l a b)
  · have r := inner_low u g
    refine .aa (fun t => ?_) ?_ (fun t => ?_)
    · rw [delta u]; simp [g,r]; omega
    · unfold curl; rw [folded]
      exact crowd_pair (p:=Low l k) u l r g
    · unfold between
      rw [delta u,delta u]
      simp [g,r,nest h g,nest h r]; omega
  by_cases i : Low l k (inner l a b)
  · refine .mixed (by funext t; rw [delta u]; simp [lower,g,i]) ?_ ?_
    · unfold curl; rw [folded]
      exact crowd_one (p:=Low l k) (in_bound u l) i (picked u l).1
    by_cases w : Low l K (outer l a b)
    · right; constructor
      · rw [curl_between h]
        exact crowd_one (p:=fun i => Low l K i ∧ ¬Low l k i)
          (out_bound u l) ⟨w,g⟩ (picked u l).2.1
      · intro t; unfold between
        rw [delta u,delta u]
        simp [i,g,w,nest h i]; omega
    · left; intro t; unfold between
      rw [delta u,delta u]
      simp [i,g,w,nest h i]; omega
  by_cases z : Low l K (outer l a b)
  · have v := inner_low u z
    refine .bb (fun t => ?_) ?_ (fun t => ?_)
    · rw [delta u]; simp [g,i]
    · rw [curl_between h]
      exact crowd_pair (p:=fun i => Low l K i ∧ ¬Low l k i) u l ⟨v,i⟩ ⟨z,g⟩
    · unfold between
      rw [delta u,delta u]
      simp [g,i,v,z]; omega
  · refine .rest (fun t => ?_) (fun t => ?_)
    · rw [delta u]; simp [g,i]
    · unfold between
      rw [delta u,delta u]
      simp [g,i,z]; omega

#print axioms curl_between
#print axioms delta
#print axioms show_step
end PaidDyad
