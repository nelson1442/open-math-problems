import PaidSwitch
namespace PaidNormalize
open PaidSwitch PaidMass PaidClock PaidPhysical

variable {m x y : Nat} {i j r : Int} {S T : Conf} {R Q : Clock} {es : List Event}
  {e p : Event}

/-- A core that was postponed into the batch after the layer with r
    remaining must lie strictly beyond a previously positive endpoint
    of that very layer. -/
def Barrier (m : Nat) (R : Clock) (j r : Int) : Prop :=
  ∃ w : Int, width m w=r ∧ 0<r ∧ R w<r ∧
    ((j<w ∧ w≤m) ∨ ((m:Int)≤w ∧ w<j))

def Loaded (m : Nat) (R : Clock) (e : Event) : Prop :=
  e.tick=2*(m:Int)+1 ∨
  (∃ r : Int, e.tick=2*r ∧ 0<r ∧ r≤width m e.site ∧
    R e.site<r ∧ ∀ i, near e.site i → R i ≤ r) ∨
  (∃ r : Int, e.tick=2*r-1 ∧ Barrier m R e.site r)

theorem Barrier.lower (z : Barrier m R j r) (d : ∀ w, Q w ≤ R w) :
    Barrier m Q j r := by
  obtain ⟨w,a,b,c,t⟩ := z
  exact ⟨w,a,b,Int.lt_of_le_of_lt (d w) c,t⟩

theorem Barrier.beyond (z : Barrier m R j r) : width m j < r := by
  obtain ⟨w,a,_,_,t⟩ := z
  unfold width at *
  omega

theorem Barrier.extend (z : Barrier m R j r) (o : near j i) (c : width m i < R i) :
    Barrier m R i r := by
  obtain ⟨w,a,b,u,t⟩ := z
  have ne : i≠w := by intro h; subst i; omega
  exact ⟨w,a,b,u,by unfold near at o; omega⟩

theorem Barrier.later (z : Barrier m R j r) (o : near j i)
    (active : R i ≤ width m i) : R i < r := by
  obtain ⟨w,a,_,u,t⟩ := z
  by_cases e : i=w
  · subst i; exact u
  unfold near at o
  unfold width at *
  omega

theorem Loaded.lower (z : Loaded m R e) (d : ∀ w, Q w ≤ R w) : Loaded m Q e := by
  rcases z with u|⟨h,a,b,c,f,g⟩|⟨h,a,b⟩
  · exact Or.inl u
  · exact Or.inr (Or.inl ⟨h,a,b,c,Int.lt_of_le_of_lt (d _) f,
        fun w n => Int.le_trans (d w) (g w n)⟩)
  · exact Or.inr (Or.inr ⟨h,a,b.lower d⟩)

theorem Loaded.later (z : Loaded m R e) (o : near e.site i)
    (active : R i ≤ width m i) : 2*R i ≤ e.tick := by
  rcases z with u|⟨h,a,_,_,_,g⟩|⟨h,a,b⟩
  · unfold width at active; omega
  · have t := g i o; omega
  · have t := b.later o active; omega

/-- The first core shot touched by a positive one is forced: the
    positive was the endpoint, the core is immediately beyond it, and
    this is the final core firing at the latter site. -/
theorem forced {w : Int} (hr : r≤width m w) (o : near w i)
    (u : R i≤r) (c : width m i<R i) :
    width m w=r ∧ width m i=r-1 ∧ R i=r ∧
    ((i=w-1 ∧ w≤m) ∨ ((m:Int)≤w ∧ i=w+1)) := by
  unfold width at *
  unfold near at o
  omega

theorem assigned (v : Valid m S R) (u : Legal (2*m+1) e.site S T e.low e.high)
    (a : Admits m R es e) (h : ∀ p ∈ es, Loaded m R p) : Loaded m (drop R e.site) e := by
  have d : ∀ w, drop R e.site w ≤ R w := by intro w; unfold drop; omega
  rcases a with ⟨pos,eq⟩|⟨c,start|⟨r,t,p,mem,o,before⟩⟩
  · obtain ⟨steps,_,_⟩ := v.positive u pos
    refine Or.inr (Or.inl ⟨_,eq,(v.needed u).1,pos,?_,?_⟩)
    · unfold drop; omega
    · intro i w
      by_cases a : i=e.site
      · subst i; exact d _
      have y := steps i (by unfold adj; unfold near at w; omega)
      have k := d i; omega
  · exact Or.inl start
  · rcases h p mem with g|⟨q,w,b,hr,low,nb⟩|⟨q,w,bar⟩
    · exact Or.inl (by omega)
    · have e' : q=r := by omega
      subst q
      obtain ⟨fw,_,_,loc⟩ := forced hr o (nb _ o) c
      have z : Barrier m R e.site r := ⟨p.site,fw,b,low,by omega⟩
      exact Or.inr (Or.inr ⟨r,t,z.lower d⟩)
    · have e' : q=r := by omega
      subst q
      exact Or.inr (Or.inr ⟨r,t,(bar.extend o c).lower d⟩)

theorem loaded (p : Schedule m S R es) : ∀ e ∈ es, Loaded m R e := by
  induction p with
  | start => intros; contradiction
  | @next S T R es z q move ad _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with eq | old
    · subst e; exact assigned q.valid move ad ih
    · exact (ih e old).lower (by intro w; unfold drop; omega)

theorem nearest (o : es.Pairwise (fun a b => a.tick ≤ b.tick))
    (seen : ∃ p ∈ es, near p.site i) :
    ∃ p ∈ es, near p.site i ∧ ∀ q ∈ es, near q.site i → p.tick≤q.tick := by
  induction es with
  | nil => obtain ⟨_,w,_⟩ := seen; contradiction
  | cons z es ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp o
    by_cases h : near z.site i
    · refine ⟨z,by simp,h,?_⟩
      intro q w _
      rcases List.mem_cons.mp w with eq|t
      · subst q; omega
      · exact a _ t
    have t : ∃ p ∈ es, near p.site i := by
      obtain ⟨p,w,n⟩ := seen
      exact ⟨p,(List.mem_cons.mp w).resolve_left (by intro e; subst p; contradiction),n⟩
    obtain ⟨p,w,n,u⟩ := ih b t
    refine ⟨p,List.mem_cons_of_mem _ w,n,?_⟩
    intro q j k
    exact u q ((List.mem_cons.mp j).resolve_left (by intro e; subst q; contradiction)) k

theorem chooseTick (q : Schedule m S R es) (s : Shot) :
    ∃ t, Admits m R es ⟨s,t⟩ ∧ CanInsert ⟨s,t⟩ es := by
  by_cases pos : R s.site ≤ width m s.site
  · exact ⟨2*R s.site,Or.inl ⟨pos,rfl⟩,fun p h o => (loaded q p h).later o pos⟩
  by_cases seen : ∃ p ∈ es, near p.site s.site
  · obtain ⟨p,w,n,u⟩ := nearest q.sorted seen
    let r := (p.tick+1)/2
    have relation : p.tick=2*r ∨ p.tick=2*r-1 := by unfold r; omega
    refine ⟨2*r-1,Or.inr ⟨show width m s.site<R s.site by omega,
      Or.inr ⟨r,rfl,p,w,n,relation⟩⟩,?_⟩
    intro b h o
    change 2*r-1≤b.tick
    have t := u b h o
    omega
  · exact ⟨2*(m:Int)+1,Or.inr ⟨show width m s.site<R s.site by omega,Or.inl rfl⟩,
        fun p w n => (seen ⟨p,w,n⟩).elim⟩

/-- Starting only from legal labelled firings, recover a normalized
    history with identical final placement and the same selected pairs. -/
theorem normalize {shots : List Shot} (u : Path m S shots) :
    ∃ R es, Schedule m S R es ∧ (records es).Perm shots := by
  induction u with
  | start => exact ⟨_,_,.start,List.Perm.refl _⟩
  | next s _ move ih =>
    obtain ⟨R,es,q,h⟩ := ih
    obtain ⟨t,a,b⟩ := chooseTick q s
    obtain ⟨fs,w,l⟩ := q.insert ⟨s,t⟩ move a b
    exact ⟨_,_,w,(l.map Event.toShot).trans (List.Perm.cons s h)⟩

theorem normal_halt {shots : List Shot} (u : Path m S shots)
    (halted : Halted (2*m+1) S) :
    ∃ es, Schedule m S (fun _ => 0) es ∧ (records es).Perm shots ∧
      es.Pairwise (fun x y => x.tick ≤ y.tick) := by
  obtain ⟨R,es,q,h⟩ := normalize u
  have endR : R = fun _ => 0 := funext (q.valid.done halted)
  subst R
  exact ⟨es,q,h,q.sorted⟩

/-- A non-initial core whose tag did not previously occur has a direct
    positive predecessor from the adjacent endpoint. No farther core can
    interpose first at the same tick. -/
theorem firstCore (p : Schedule m S R es)
    (a : Admits m R es e) (t : e.tick=2*r-1) (hr : r≤m)
    (fresh : ∀ q ∈ es, q.tick ≠ e.tick) :
    ∃ z ∈ es, z.tick=2*r ∧ width m z.site=r ∧ width m e.site=r-1 ∧ R e.site=r ∧
      ((e.site=z.site-1 ∧ z.site≤m) ∨ ((m:Int)≤z.site ∧ e.site=z.site+1)) := by
  rcases a with ⟨_,x⟩|⟨c,y|⟨s,q,z,w,o,h⟩⟩
  · omega
  · omega
  have pre := fresh z w
  have tick : z.tick=2*r := by omega
  rcases loaded p z w with u|⟨d,u,_,b,_,l⟩|⟨_,u,_⟩
  · omega
  · have eq : d=r := by omega
    subst d
    exact ⟨z,w,tick,forced b o (l _ o) c⟩
  · omega

#print axioms assigned
#print axioms loaded
#print axioms chooseTick
#print axioms normalize
#print axioms normal_halt
#print axioms firstCore
end PaidNormalize
