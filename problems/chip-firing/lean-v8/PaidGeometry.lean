import PaidShape
namespace PaidGeometry
open PaidClock PaidNormalize PaidMass PaidPhysical PaidPass PaidMoves PaidSwitch PaidHistory
  PaidSlice PaidShape

def A (r : Int) : Int := r
def B (m : Nat) (r : Int) : Int := 2*(m:Int)-r+1

/-- A cut records the complete history up to this instant through es,
    in reverse chronological order. -/
structure Checkpoint where
  pos : Conf
  rem : Clock
  past : List Event

def At (m : Nat) (r : Int) (c : Checkpoint) : Prop := Cut m r c.pos c.rem c.past

structure Interval (m : Nat) (r : Int) (c x d : Checkpoint) : Prop where
  enter : At m r c
  wave : Slice m (2*r) c.pos c.rem c.past x.pos x.rem x.past
  batch : Slice m (2*r-1) x.pos x.rem x.past d.pos d.rem d.past
  exit : At m (r-1) d

def earlier (c d : Checkpoint) : Prop := ∃ a, d.past = a ++ c.past

variable {m : Nat} {i j r : Int} {S X T : Conf} {R F Q : Clock}
  {es fs : List Event} {c x d z : Checkpoint}

theorem earlier.refl (c : Checkpoint) : earlier c c := ⟨[],rfl⟩
theorem earlier.trans (a : earlier c d) (b : earlier d z) : earlier c z := by
  obtain ⟨u,g⟩ := a
  obtain ⟨v,e⟩ := b
  exact ⟨v++u,by rw [e,g,List.append_assoc]⟩

theorem spanList {t} (u : Slice m t S R es T Q fs) : ∃ a, fs = a ++ es := by
  induction u with
  | nil => exact ⟨[],rfl⟩
  | cons e _ _ _ _ _ _ ih =>
    obtain ⟨a,t⟩ := ih
    exact ⟨a++[e],by rw [t,List.append_assoc]; rfl⟩

theorem Interval.precedes (u : Interval m r c x d) : earlier c d :=
  earlier.trans (d:=x) (spanList u.wave) (spanList u.batch)

theorem prior (p : At m (r-1) d) (rm : r≤m) :
    ∃ c x, Interval m r c x d := by
  obtain ⟨S,R,es,X,F,zs,w,a,b⟩ := Cut.extract p rm
  exact ⟨⟨S,R,es⟩,⟨X,F,zs⟩,w,a,b,p⟩

theorem wide (m : Nat) (r j : Int) : r≤width m j ↔ A r≤j ∧ j<B m r := by
  unfold width A B; omega

theorem edges (m : Nat) (r : Int) (rm : r≤m) :
    width m (A r-1)=r-1 ∧ width m (B m r)=r-1 := by
  unfold width A B; omega

theorem Interval.window (u : Interval m r c x d) (rm : r≤m) :
    Window m r c.rem x.rem (A r) (B m r) := by
  obtain ⟨inside,bound⟩ := geometry u.enter u.exit u.wave u.batch rm
  obtain ⟨l,h⟩ := edges m r rm
  refine ⟨by unfold A B; omega,fun j a _ => (wide m r j).mp a,
      fun j a b => inside j ((wide m r j).mpr ⟨a,b⟩),?_,?_⟩
  · exact Or.symm (bound _ l).2
  · exact Or.symm (bound _ h).2

/-- No layer shape is assumed. Both incoming-clock alternatives and
    their canonical two-sweep decomposition follow from the ordered path. -/
theorem Interval.shape (u : Interval m r c x d) (rm : r≤m) :
    Shape (2*m+1) c.pos x.pos c.rem r (A r) (B m r) :=
  classify u.wave.band (Cut.schedule u.enter).valid (u.window rm)

theorem Interval.remote (u : Interval m r c x d) (rm : r≤m)
    (a b : Int) (lo : A r ≤ a) (hi : b ≤ B m r)
    (l : a=A r → c.rem (A r-1)=r-1)
    (t : b=B m r → c.rem (B m r)=r-1) :
    Remote (2*m+1) a b x.pos d.pos := by
  obtain ⟨_,bound⟩ := geometry u.enter u.exit u.wave u.batch rm
  apply u.batch.untouched rm
  intro j h z
  by_cases mid : A r ≤ j ∧ j < B m r
  · exact Or.inl ((wide _ _ _).mpr mid)
  obtain ⟨low,high⟩ := edges m r rm
  right
  by_cases e : j=A r-1
  · subst j; rw [(bound _ low).1,low,l (by omega)]
    omega
  · have p : j=B m r := by omega
    subst j; rw [(bound _ high).1,high,t (by omega)]
    omega

theorem Interval.coreFirst {e : Event} {Y : Conf}
    (u : Interval m r c x d) (rm : r≤m)
    (ad : Admits m x.rem x.past e) (eq : e.tick=2*r-1)
    (_move : Legal (2*m+1) e.site x.pos Y e.low e.high) :
    (e.site=A r-1 ∨ e.site=B m r) ∧ x.rem e.site=r := by
  have aux {S R es T Q fs} (q : Schedule m S R es)
      (p : Slice m (2*r) S R es T Q fs) (w : ∀ z ∈ es, 2*r<z.tick) :
      Schedule m T Q fs ∧ (∀ z ∈ fs, 2*r≤z.tick) := by
    have prev : ∀ z ∈ es, 2*r≤z.tick := fun z h => by have g := w z h; omega
    clear w
    induction p with
    | nil => exact ⟨q,prev⟩
    | cons y _ m a o t _ ih =>
      apply ih (.next y q m a o)
      intro z hz
      rcases List.mem_cons.mp hz with e|h
      · subst z; omega
      · exact prev z h
  obtain ⟨v,b⟩ := aux (Cut.schedule u.enter) u.wave (Cut.earlier u.enter)
  obtain ⟨p,_,_,pw,_,val,side⟩ := firstCore v ad eq rm
    (fun y h => by have z := b y h; omega)
  exact ⟨by unfold width at pw; unfold A B; omega,val⟩

#print axioms prior
#print axioms Interval.shape
#print axioms Interval.remote
#print axioms Interval.coreFirst
end PaidGeometry
