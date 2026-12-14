import PaidNormalize
import PaidHistory
namespace PaidSlice
open PaidSwitch PaidMass PaidClock PaidPhysical PaidNormalize PaidHistory

/-- A consecutive run of a single assigned tick, chronologically.
    es retains the earlier events, newest first. -/
inductive Slice (m : Nat) (t : Int) :
    Conf → Clock → List Event → Conf → Clock → List Event → Prop
  | nil {S R es} : Slice m t S R es S R es
  | cons {S R es X T Q fs} (e : Event) :
      Schedule m S R es → Legal (2*m+1) e.site S X e.low e.high →
      Admits m R es e → Before e es → e.tick=t →
      Slice m t X (drop R e.site) (e::es) T Q fs → Slice m t S R es T Q fs

/-- Enough information to recognize a wave of positive shots. -/
inductive Band (m : Nat) (r : Int) : Conf → Clock → Conf → Clock → Prop
  | nil {S R} : Band m r S R S R
  | cons {S R X T Q x y} (i : Int) :
      Legal (2*m+1) i S X x y → R i=r → r≤width m i →
      Band m r X (drop R i) T Q → Band m r S R T Q

variable {m : Nat} {i j r h t : Int} {S T X : Conf} {R Q F : Clock}
  {es fs : List Event} {e : Event}

theorem Slice.snoc (p : Slice m t S R es T Q fs) (q : Schedule m T Q fs)
    (u : Legal (2*m+1) e.site T X e.low e.high)
    (ad : Admits m Q fs e) (b : Before e fs) (eq : e.tick=t) :
    Slice m t S R es X (drop Q e.site) (e::fs) := by
  induction p with
  | nil => exact .cons e q u ad b eq .nil
  | cons z s w a o g _ ih => exact .cons z s w a o g (ih q u ad b)

theorem extract (q : Schedule m T Q fs) (ge : ∀ e ∈ fs, t ≤ e.tick) :
    ∃ S R es, Schedule m S R es ∧ (∀ e ∈ es, t < e.tick) ∧ Slice m t S R es T Q fs := by
  induction q with
  | start => exact ⟨_,_,_,.start,by intros; contradiction,.nil⟩
  | next e p u a b ih =>
    have et := ge e (by simp)
    by_cases eq : e.tick=t
    · obtain ⟨S,R,es,w,v,z⟩ := ih (fun q h => ge q (List.mem_cons_of_mem _ h))
      exact ⟨_,_,_,w,v,z.snoc p u a b eq⟩
    · refine ⟨_,_,_,.next e p u a b,?_,.nil⟩
      intro x hx
      rcases List.mem_cons.mp hx with ex|mem
      · subst x; omega
      · have l := b x mem; omega

theorem notPast (q : Schedule m S R es)
    (gt : ∀ e ∈ es, 2*r < e.tick) (wide : r≤width m i) : r≤R i := by
  induction q with
  | start =>
    have h := (tri_bound (width m i)).2
    unfold initial; omega
  | @next S T R es e _ _ a _ ih =>
    have before := ih (fun p h => gt p (List.mem_cons_of_mem _ h))
    have high := gt e (by simp)
    by_cases eq : e.site=i
    · unfold Admits at a
      rw [eq] at a ⊢
      rcases a with ⟨_,t⟩|⟨c,_⟩ <;> unfold drop <;> omega
    · unfold drop; omega

theorem Slice.band (p : Slice m (2*r) S R es T Q fs) : Band m r S R T Q := by
  induction p with
  | nil => exact .nil
  | cons e _ u a _ eq _ ih =>
    rcases a with ⟨w,b⟩|⟨_,v|⟨d,v,_⟩⟩
    · exact .cons e.site u (by omega) (by omega) ih
    · omega
    · omega

theorem Band.smaller (p : Band m r S R T Q) (j : Int) : Q j≤R j := by
  induction p with
  | nil => omega
  | cons _ _ _ _ _ ih => unfold drop at ih; omega

theorem Band.freeze (p : Band m r S R T Q) (z : width m j<r ∨ R j<r) : Q j=R j := by
  induction p with
  | nil => rfl
  | @cons _ R _ _ _ _ _ i _ h w _ ih =>
    have ne : j≠i := by intro t; subst j; omega
    rw [ih (by unfold drop; omega)]; unfold drop; omega

theorem Band.bound (p : Band m r S R T Q) (u : Q j<r) : R j≤r := by
  induction p with
  | nil => omega
  | @cons _ R _ _ _ _ _ i _ h w _ ih =>
    have a := ih u
    by_cases e : j=i
    · subst j; omega
    · unfold drop at a; omega

theorem Band.valid (p : Band m r S R T Q) (v : Valid m S R) : Valid m T Q := by
  induction p with
  | nil => exact v
  | cons _ u _ _ _ ih => exact ih (v.step u)

/-- A core batch after the r-layer lies outside the active interval;
    only a still-pending boundary may be rewritten. -/
theorem core_site (q : Schedule m S R es) (u : Legal (2*m+1) e.site S T e.low e.high)
    (a : Admits m R es e) (eq : e.tick=2*r-1) (rm : r≤m) :
    width m e.site < r ∧ width m e.site < R e.site := by
  have z := assigned q.valid u a (loaded q)
  rcases a with ⟨_,w⟩|⟨c,_⟩
  · omega
  rcases z with l|⟨_,w,_⟩|⟨t,w,bar⟩
  · omega
  · omega
  · have x := bar.beyond
    omega

theorem Slice.fixed (p : Slice m (2*r-1) S R es T Q fs)
    (rm : r≤m) (stop : r≤width m j ∨ R j≤width m j) : Q j=R j := by
  induction p with
  | nil => rfl
  | @cons _ R _ _ _ _ _ e q u a _ eq _ ih =>
    obtain ⟨l,d⟩ := core_site q u a eq rm
    have ne : j≠e.site := by intro t; subst j; omega
    rw [ih (by unfold drop; omega)]; unfold drop; omega

theorem Slice.untouched (p : Slice m (2*r-1) S R es T Q fs)
    (rm : r≤m) (a b : Int)
    (stop : ∀ j, a-1 ≤ j → j ≤ b → r≤width m j ∨ R j≤width m j) :
    Remote (2*m+1) a b S T := by
  suffices aux : ∀ X, Remote (2*m+1) a b X S → Remote (2*m+1) a b X T from aux _ .empty
  induction p with
  | nil => exact fun _ h => h
  | @cons S R _ _ _ _ _ e q u ad _ eq _ ih =>
    obtain ⟨l,d⟩ := core_site q u ad eq rm
    have out : e.site+1<a ∨ b<e.site := by
      by_cases h : a-1≤e.site ∧ e.site≤b
      · have x := stop e.site h.1 h.2; omega
      · omega
    intro X h
    exact ih (by
      intro j hj jg
      have y := stop j hj jg
      unfold drop; omega) X (.next h u out)


/-- State after a batch, before the next positive tick 2h.
    For h=0 this includes every normalized halted path. -/
structure Cut (m : Nat) (h : Int) (T : Conf) (Q : Clock) (fs : List Event) : Prop where
  schedule : Schedule m T Q fs
  earlier : ∀ e ∈ fs, 2*h < e.tick
  waiting : ∀ i, h≤width m i → Q i≤h

theorem Cut.finish (q : Schedule m T (fun _ => 0) fs) :
    Cut m 0 T (fun _ => 0) fs := by
  refine ⟨q,?_,fun _ _ => Int.le_refl _⟩
  intro e mem
  rcases loaded q e mem with u|⟨r,t,w,_⟩|⟨r,t,w⟩
  · omega
  · omega
  · obtain ⟨_,_,h,_⟩ := w; omega

theorem Cut.ready (p : Cut m h T Q fs) (w : h≤width m i) : Q i=h := by
  have a := p.waiting i w
  have b := notPast p.schedule p.earlier w
  omega

theorem Cut.extract (p : Cut m (r-1) T Q fs) (rm : r≤m) :
    ∃ S R es X F zs, Cut m r S R es ∧ Slice m (2*r) S R es X F zs ∧
      Slice m (2*r-1) X F zs T Q fs := by
  obtain ⟨X,F,zs,v,early,core⟩ := PaidSlice.extract p.schedule (t:=2*r-1)
    (fun e he => by have w := p.earlier e he; omega)
  obtain ⟨S,R,es,q,before,block⟩ := PaidSlice.extract v (t:=2*r)
    (fun e he => by have w := early e he; omega)
  refine ⟨S,R,es,X,F,zs,⟨q,before,?_⟩,block,core⟩
  intro j wide
  have L := core.fixed rm (Or.inl wide)
  have A := p.waiting j (by omega)
  exact block.band.bound (by omega)

/-- Interior sites have clock r at the start and r-1 at the end of
    the positive block. Exterior sites are complete (r-1) or pending
    (r). The block itself cannot touch either exterior site. -/
theorem geometry {zs}
    (before : Cut m r S R es) (after : Cut m (r-1) T Q fs)
    (u : Slice m (2*r) S R es X F zs) (v : Slice m (2*r-1) X F zs T Q fs)
    (rm : r≤m) :
    (∀ j, r≤width m j → R j=r ∧ F j=r-1) ∧
    (∀ j, width m j=r-1 → F j=R j ∧ (R j=r ∨ R j=r-1)) := by
  have inner : ∀ j, r≤width m j → R j=r ∧ F j=r-1 := by
    intro j w
    have x := v.fixed rm (Or.inl w)
    have y := after.ready (i:=j) (by omega)
    exact ⟨before.ready w,by omega⟩
  refine ⟨inner,?_⟩
  intro j w
  obtain ⟨i,wide,edge⟩ : ∃ i, r≤width m i ∧ adj i j := by
    unfold width at w
    by_cases q : j<m
    · exact ⟨j+1,by unfold width; omega,by unfold adj; omega⟩
    · exact ⟨j-1,by unfold width; omega,by unfold adj; omega⟩
  obtain ⟨_,endval⟩ := inner i wide
  have a := (u.band.valid before.schedule.valid).slope i j edge (by omega)
  have b := notPast before.schedule (r:=r-1)
    (fun e mem => by have y := before.earlier e mem; omega) (i:=j) (by omega)
  have z := u.band.freeze (j:=j) (Or.inl (by omega))
  exact ⟨z,by omega⟩

#print axioms extract
#print axioms notPast
#print axioms Slice.band
#print axioms Slice.untouched
#print axioms Cut.extract
#print axioms geometry
end PaidSlice
