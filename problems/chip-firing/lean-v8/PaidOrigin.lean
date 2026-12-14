import PaidBirthplace
namespace PaidOrigin
open PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {e' : Event}

theorem below (p : Schedule m S Q es) (h : k≤2*m+1) (g : Above m k l S Q 1) (z : debt m l Q 0=0)
    (w : ¬Surplus m k l S Q 1) : PaidWall.Wall m k l S Q := by
  intro x a b d y t
  by_cases e : x=1
  · subst x
    rw [show (1:Int)-1=0 by omega] at y t
    by_cases j : ray m k l S 1=D m k l-1+2
    · exact (w ⟨a,b,by simpa using z,d,j⟩).elim
    have c := capacity p l h a b (by simpa only [show (1:Int)-1=0 by omega,z] using Int.le_refl (0:Int)) (by omega)
    rw [show (1:Int)-1=0 by omega] at c; omega
  exact g x (by omega) b d y t

theorem stable (u : Run m S Q T R) (p : Schedule m S Q es)
    (h : k≤2*m+1) (sm : D m k l<m) (a : debt m l Q 0=0)
    (b : debt m l R 0=0) (g : Above m k l S Q 1)
    (w : ¬Surplus m k l S Q 1) : PaidWall.Wall m k l T R := by
  have z := below p h g a w
  clear w g
  induction u generalizing es with
  | nil => exact z
  | @cons S Q fs X T R e q v ad f r ih =>
    have y := r.mono (site m l 0)
    have ne : e.site≠site m l 0 := by
      intro eq; rw [eq] at y; unfold debt drop at *; omega
    apply ih (Schedule.next e q v ad f) (by unfold debt drop at *; omega) b
    apply PaidWall.step q v ad f h z
    intro x a' _ eq _ _ _ ex
    have t : x≠1 := by
      intro d
      rw [show x-1=0 by omega] at eq; exact ne eq
    by_cases ok : PaidFront.Eligible m k l (x-1)
    · exact (ex.elim t (fun n => n ok)).elim
    unfold PaidFront.Eligible D at *
    omega

theorem old_arm (w : Source m c) (r : Run m c.pos c.rem S Q) (h : k≤2*m+1)
    (sm : D m k l<m) (d : debt m l Q 0=0) :
    Surplus m k l c.pos c.rem 1 ∨ PaidWall.Wall m k l S Q := by
  by_cases prev : Surplus m k l c.pos c.rem 1
  · exact Or.inl prev
  have center : debt m l c.rem 0=0 := by unfold debt; rw [center_site,w.at_zero]; omega
  exact Or.inr (stable r w.schedule h sm center d (w.above h sm) prev)

theorem central (p : Band m m S Q T R) (a : Q m=m) (b : R m=(m:Int)-1) :
    ∃ i j, Legal (2*m+1) m S T i j ∧ R=drop Q m := by
  cases p with
  | nil => omega
  | @cons _ _ X _ _ x y i u h w r =>
    have q : i=m := by unfold width at w; omega
    subst i
    cases r with
    | nil => exact ⟨x,y,u,rfl⟩
    | cons j _ g d _ =>
      have t : j=m := by unfold width at d; omega
      subst j; unfold drop at g; omega

theorem head_move (u : Slice m t S Q es T R fs) (z : Q x≠R x) :
    ∃ e X, Legal (2*m+1) e.site S X e.low e.high ∧ Admits m Q es e ∧
      e.tick=t ∧ Before e es ∧ Run m X (drop Q e.site) T R := by
  cases u with
  | nil => contradiction
  | cons e _ v a b eq r => exact ⟨e,_,v,a,eq,b,of_slice r⟩

theorem gateway (u : Interval m m c a b) (z : debt m l c.rem 1=1) :
    ∃ i j e X, Legal (2*m+1) (site m l 0) c.pos a.pos i j ∧
      a.rem=drop c.rem (site m l 0) ∧
      e.site=site m l 1 ∧ Legal (2*m+1) e.site a.pos X e.low e.high ∧
      Admits m a.rem a.past e ∧ Before e a.past ∧ Run m X (drop a.rem e.site) b.pos b.rem := by
  have hm : width m m=m := by unfold width; omega
  obtain ⟨h,r⟩ := geometry u.enter u.exit u.wave u.batch (by omega)
  obtain ⟨d,v⟩ := h m (by omega)
  obtain ⟨i,j,p,w⟩ := central u.wave.band d v
  have eq : width m (site m l 1)=(m:Int)-1 := site_shape m _ (by omega)
  have y := (r _ eq).1
  have g := Cut.ready u.exit (i:=site m l 1) (by omega)
  obtain ⟨e,X,L,ad,t,o,Z⟩ := head_move (x:=site m l 1) u.batch
    (by unfold debt at z; omega)
  obtain ⟨m1,n1⟩ := u.coreFirst (by omega) ad t L
  have n2 := ((Cut.schedule u.enter).valid.positive p (by omega)).2.1
  have val : e.site=site m l 1 := by
    unfold A B at m1; rw [w] at n1
    unfold drop at n1
    unfold debt at z
    rcases m1 with q|q <;> rw [q] at n1 ⊢
    · cases l <;> simp [site] at z ⊢ <;> omega
    · rw [show 2*(m:Int)-m+1=m+1 by omega] at n1 ⊢
      cases l <;> simp [site] at z ⊢ <;> omega
  rw [center_site]
  exact ⟨i,j,e,X,p,w,val,L,ad,o,Z⟩

#print axioms old_arm
#print axioms central
#print axioms gateway
end PaidOrigin
