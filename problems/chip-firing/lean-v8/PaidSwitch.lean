import PaidClock
namespace PaidSwitch
open PaidClock PaidMass PaidPhysical

variable {n m x y a b : Nat} {i j : Int} {S X T : Conf} {R : Clock}

theorem far_sym (o : far i j) : far j i := by unfold far at *; omega
theorem noNear (o : far i j) : ¬ near i j := by unfold far at *; unfold near; omega
theorem far_drop (o : far i j) (R : Clock) : drop R i j = R j := by
  unfold far at o
  unfold drop; omega

theorem drops (i j : Int) (R : Clock) :
    drop (drop R i) j = drop (drop R j) i := by
  funext v
  unfold drop
  omega

theorem switch (p : Legal n i S X x y) (q : Legal n j X T a b)
    (d : far i j) : ∃ Y, Legal n j S Y a b ∧ Legal n i Y T x y := by
  have an := Nat.lt_trans q.lt q.bound
  have bn := q.bound
  have xn := Nat.lt_trans p.lt p.bound
  have yn := p.bound
  have A := q.l
  have B := q.r
  rw [p.move a an] at A
  rw [p.move b bn] at B
  unfold far at d
  have ax : a≠x := by intro e; rw [if_pos e] at A; omega
  have bx : b≠x := by intro e; rw [if_pos e] at B; omega
  rw [if_neg ax] at A
  rw [if_neg bx] at B
  have ay : a≠y := by intro e; rw [if_pos e] at A; omega
  have by' : b≠y := by intro e; rw [if_pos e] at B; omega
  rw [if_neg ay] at A
  rw [if_neg by'] at B
  let Y : Conf := fun z => if z=a then j-1 else if z=b then j+1 else S z
  refine ⟨Y,⟨q.lt,bn,A,B,fun _ _ => rfl⟩,p.lt,yn,?_,?_,?_⟩
  · simp [Y,Ne.symm ax,Ne.symm bx,p.l]
  · simp [Y,Ne.symm ay,Ne.symm by',p.r]
  · intro z hz
    rw [q.move z hz,p.move z hz]
    unfold Y
    by_cases w : z=x
    · subst z; simp [Ne.symm ax,Ne.symm bx]
    by_cases w' : z=y
    · subst z; simp [Ne.symm ay,Ne.symm by']
    · simp [w,w']

structure Shot where
  site : Int
  low : Nat
  high : Nat
deriving DecidableEq

structure Event extends Shot where
  tick : Int
deriving DecidableEq

def records (es : List Event) := es.map Event.toShot

/-- Events are listed newest first. A positive shot with r remaining
    gets tick 2r; its following core batch has tick 2r-1. A core with no
    positive ancestor has tick 2m+1. -/
def Admits (m : Nat) (R : Clock) (es : List Event) (e : Event) : Prop :=
  (R e.site ≤ width m e.site ∧ e.tick=2*R e.site) ∨
  (width m e.site < R e.site ∧
    (e.tick=2*(m:Int)+1 ∨ ∃ r : Int, e.tick=2*r-1 ∧
      ∃ p ∈ es, near p.site e.site ∧ (p.tick=2*r ∨ p.tick=2*r-1)))

def Before (e : Event) (es : List Event) : Prop := ∀ p ∈ es, e.tick≤p.tick
def CanInsert (e : Event) (es : List Event) : Prop :=
  ∀ p ∈ es, near p.site e.site → e.tick≤p.tick

theorem Admits.keep {e : Event} {Q : Clock} {es fs : List Event}
    (a : Admits m R es e) (same : Q e.site = R e.site)
    (sub : ∀ p ∈ es, near p.site e.site → p∈fs) : Admits m Q fs e := by
  unfold Admits at *
  rw [same]
  rcases a with h|⟨h,v|⟨r,t,p,w,n,q⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨h,Or.inl v⟩
  · exact Or.inr ⟨h,Or.inr ⟨r,t,p,sub p w n,n,q⟩⟩

/-- The raw legal path knows neither the odometer nor the clock tags. -/
inductive Path (m : Nat) : Conf → List Shot → Prop
  | start : Path m (center m) []
  | next {S T l} (s : Shot) : Path m S l →
      Legal (2*m+1) s.site S T s.low s.high → Path m T (s::l)

inductive Schedule (m : Nat) : Conf → Clock → List Event → Prop
  | start : Schedule m (center m) (initial m) []
  | next {S T R es} (e : Event) : Schedule m S R es →
      Legal (2*m+1) e.site S T e.low e.high →
      Admits m R es e → Before e es → Schedule m T (drop R e.site) (e::es)

theorem Schedule.valid {es} (p : Schedule m S R es) : Valid m S R := by
  induction p with
  | start => exact first m
  | next _ _ u _ _ ih => exact ih.step u

theorem Schedule.sorted {es} (p : Schedule m S R es) :
    es.Pairwise (fun x y => x.tick ≤ y.tick) := by
  induction p with
  | start => exact List.Pairwise.nil
  | next _ _ _ _ a ih => exact List.pairwise_cons.mpr ⟨a,ih⟩

/-- A fixed tick may be inserted past arbitrarily many independent
    events. The labelled output, remaining clock, and shot multiset are
    unchanged. No assumption is made about which chips a core used. -/
theorem Schedule.insert {es} (p : Schedule m S R es)
    (e : Event) (u : Legal (2*m+1) e.site S T e.low e.high)
    (ad : Admits m R es e) (ok : CanInsert e es) :
    ∃ fs, Schedule m T (drop R e.site) fs ∧ fs.Perm (e::es) := by
  induction p generalizing T with
  | start =>
    exact ⟨_,.next e .start u ad (by intro w h; contradiction),List.Perm.refl _⟩
  | @next A B Q bs z q move stamp prior ih =>
    by_cases ord : e.tick≤z.tick
    · have ord' : Before e (z::bs) := by
        intro w h
        rcases List.mem_cons.mp h with he | h'
        · subst w; exact ord
        · have t := prior w h'; omega
      exact ⟨_,.next e (.next z q move stamp prior) u ad ord', List.Perm.refl _⟩
    have far' : far z.site e.site := by
      have t : ¬near z.site e.site := fun h => ord (ok z (by simp) h)
      unfold far; unfold near at t; omega
    obtain ⟨X,v,w⟩ := switch move u far'
    have ad' : Admits m Q bs e := ad.keep (far_drop far' Q).symm (by
      intro y h o
      rcases List.mem_cons.mp h with a|b
      · subst y; exact (noNear far' o).elim
      · exact b)
    obtain ⟨fs,r,perm⟩ := ih v ad' (fun y h => ok y (List.mem_cons_of_mem _ h))
    have stamp' : Admits m (drop Q e.site) fs z :=
      stamp.keep (far_drop (far_sym far') Q)
        (fun y h _ => perm.mem_iff.mpr (List.mem_cons_of_mem _ h))
    have prior' : Before z fs := by
      intro y h
      rcases List.mem_cons.mp (perm.mem_iff.mp h) with eq | h'
      · subst y; omega
      · exact prior y h'
    rw [drops]
    exact ⟨_,.next z r w stamp' prior',
      (List.Perm.cons z perm).trans (List.Perm.swap _ _ _)⟩

#print axioms switch
#print axioms Schedule.insert
end PaidSwitch
