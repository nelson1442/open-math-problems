import PaidEven
namespace PaidStrict
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidProfile PaidFlux PaidBirth PaidChain PaidRays PaidSlice
open scoped Classical

variable {m k a b : Nat} {S T : Conf} {l : Bool} {x t j p r : Int} {Q R : Clock}
  {es : List Event}

/-- Exclude rank 2m and the central layer: only there can
    the incoming maximum turn a dry ray wet. -/
def Eligible (m k : Nat) (l : Bool) (p : Int) : Prop :=
  rank (2*m+1) k l = 2*D m k l ∧ D m k l<m ∧ 1≤p

/-- The initial exterior counterweight. At threshold p+1 the opposite
    complete arm obeys its elementary cap. Convert it by complementation
    to an inward-facing bound for the whole sweep. -/
theorem opposite_start (q : Schedule m S Q es) (h : k≤2*m+1) (e : Eligible m k l p)
    (lo : 0≤p) (hi : p<m)
    (v : Q (site m l (-p-1))=m-p-1) (w : Q (site m l (-p))=m-p) :
    ray m k l S (-p) ≤ D m k l+p := by
  have z : Q (site m (!l) (p+1))=m-p-1 := by
    rw [show p+1= -(-p-1) by omega, PaidRays.flip]; exact v
  have y : Q (site m (!l) (p+1-1))=m-p := by
    rw [show p+1-1= -(-p) by omega, PaidRays.flip]; exact w
  have g := full_count q (!l) (x:=p+1) (by omega) (by omega)
  rw [z,y] at g
  have d := (opposite m k l).2
  unfold Eligible at e
  rw [dual S l h,show 1- -p=p+1 by omega]
  by_cases b : D m k (!l)<p+1
  · rw [PaidTilt.empty q (!l) h b]; omega
  have i : debt m (!l) Q (p+1-1)=0 := by unfold debt; omega
  have o : debt m (!l) Q (p+1)=0 := by unfold debt; omega
  have c := capacity q (!l) h (x:=p+1) (by omega) (by omega) (by omega) (by omega)
  omega

/-- One invariant simultaneously records the pending and just-fired
    frontier. No assumptions about any particular choice of shot order. -/
def Front (m k : Nat) (l : Bool) (p : Int) (S : Conf) (Q : Clock) : Prop :=
  ∀ t, -p-1≤t → t≤p → (Q (site m l t)=m-p-1 ∨ (Q (site m l t)=m-p ∧ -p≤t)) →
  (∀ j, t<j → j≤p+1 → Q (site m l j)=m-p) →
  ray m k l S (t+1) ≤ D m k l-1-t

theorem init (q : Schedule m S Q es) (h : k≤2*m+1) (e : Eligible m k l p)
    (lo : 0≤p) (hi : p<m)
    (fresh : ∀ i, (m:Int)-p≤width m i → (m:Int)-p≤Q i)
    (u : ray m k l S (p+1)≤D m k l-1-p) : Front m k l p S Q := by
  intro t a b d f
  by_cases edge : t= -p-1
  · subst t
    have w := opposite_start q h e lo hi (by omega) (f (-p) (by omega) (by omega))
    rw [show -p-1+1= -p by omega]; omega
  have w := fresh (site m l t) (by unfold width site; omega)
  have full1 := full_count q l (x:=t+1) (by omega) (by omega)
  have full2 := full_count q l (x:=p+1) (by omega) (by omega)
  have z : Q (site m l p)=m-p := by
    by_cases g : p=t
    · rw [g]; omega
    · exact f _ (by omega) (by omega)
  rw [show t+1-1=t by omega,f _ (by omega) (by omega)] at full1
  rw [show p+1-1=p by omega,f _ (by omega) (by omega)] at full2
  have g := ray_segment m k l S (x:=t+1) (t:=p+1) (by omega)
  omega

theorem fire (q : Valid m S Q) (u : Legal (2*m+1) (site m l x) S T a b)
    (atx : Q (site m l x)=m-p) (wide : (m:Int)-p≤width m (site m l x))
    (pr : Front m k l p S Q) :
    Front m k l p T (drop Q (site m l x)) := by
  intro t lo hi d f
  have seg : ∀ j, t<j → j≤p+1 → Q (site m l j)=m-p ∧ j≠x := by
    intro j g h
    have z := f j g h
    unfold drop at z
    have ne : site m l j≠site m l x := by
      intro y
      rw [y] at z; omega
    exact ⟨by omega,by intro c; subst j; exact ne rfl⟩
  have fd := fun j a b => (seg j a b).1
  obtain ⟨v,y⟩ := seg (t+1) (by omega) (by omega)
  by_cases z : x=t
  · subst x
    have a1 : -p≤t := by unfold width site at wide; omega
    have prev := pr t lo hi (Or.inr ⟨atx,a1⟩) fd
    by_cases low : Low l k (outer l a b)
    · have g := (q.positive u (by omega)).2.1
      have pre : Q (site m l (t-1))=m-p-1 := by
        cases l <;> simp [site] at g atx v ⊢ <;>
          simp only [show (m:Int)-(t+1)=m-t-1 by omega,show (m:Int)-(t-1)=m-t+1 by omega,
            show (m:Int)+(t+1)=m+t+1 by omega,show (m:Int)+(t-1)=m+t-1 by omega] at v ⊢ <;> omega
      have t' := pr (t-1) (by omega) (by omega) (Or.inl pre) (by
        intro j a b
        by_cases e : j=t
        · rw [e]; exact atx
        · exact fd j (by omega) b)
      rw [show t-1+1=t by omega] at t'
      have a2 := right_le u k
      simp only [bit,low,not_true_eq_false,if_false] at a2
      omega
    · rw [flux u k (t+1)]; simp only [bit,low,and_false,if_false]; omega
  · have ne : site m l t≠site m l x := by cases l <;> simp [site] <;> omega
    unfold drop at d
    have prev := pr t lo hi (by omega) fd
    rw [flux u k (t+1)]; unfold bit; omega

theorem band (z : Band m ((m:Int)-p) S Q T R) (q : Valid m S Q) (pr : Front m k l p S Q) :
    Front m k l p T R := by
  induction z with
  | nil => exact pr
  | cons i u r w _ ih =>
    apply ih (q.step u)
    have eq := site_inv m l i
    have g := fire q (x:=along m l i) (S:=_) (T:=_) (a:=_) (b:=_)
      (by rw [eq]; exact u) (by rw [eq]; exact r) (by rw [eq]; exact w) pr
    rw [eq] at g
    exact g

variable {e : Event}
theorem bound (q : Schedule m S Q es) (u : Legal (2*m+1) e.site S T e.low e.high)
    (ad : Admits m Q es e) (b : Before e es) (eq : e.site=site m l p)
    (h : k≤2*m+1) (v : Eligible m k l p) (a : 0≤p) (z : p<m)
    (d : Q (site m l p)=m-p) (f : Q (site m l (p+1))=m-p)
    (g : ray m k l S (p+1)≤D m k l-1-p) :
    ray m k l T (p+1)≤D m k l-1-p := by
  have w : e.tick=2*((m:Int)-p) := by
    have y : width m e.site=(m:Int)-p := by rw [eq,site_shape m l a]
    have y' : Q e.site=(m:Int)-p := by rw [eq]; exact d
    rcases ad with ⟨_,t⟩|⟨_,_⟩ <;> omega
  obtain ⟨V,R,fs,old,gt,slice⟩ := extract (t:=2*((m:Int)-p)) q
    (fun e' t => by have := b e' t; omega)
  have x := PaidIncoming.stalled slice.band d k a
  have entry := PaidStrict.init old h v a z (fun _ => notPast old gt)
    (by rw [← x]; exact g)
  have final := PaidStrict.band (slice.snoc q u ad b w).band old.valid entry
  apply final p (by omega) (by omega)
  · left; rw [eq]; unfold drop; omega
  · intro j g h
    rw [show j=p+1 by omega,eq]
    have ne : site m l (p+1)≠site m l p := by
      cases l <;> simp [site] <;> omega
    unfold drop; omega

#print axioms opposite_start
#print axioms bound
end PaidStrict
