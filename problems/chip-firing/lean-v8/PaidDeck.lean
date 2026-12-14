import PaidGeometry
namespace PaidDeck
open PaidPhysical PaidMass PaidClock PaidSwitch PaidNormalize PaidProfile PaidBudget PaidScan
  PaidWave PaidUpper PaidHistory PaidSlice PaidShape PaidGeometry

/-- The future exterior import ranks and their singleton tags. These
    do not describe any inner gap after the first layer. -/
structure Shelf where
  marks : PaidLineage.Batch
  rigid : PaidLineage.Flags

def initialFrame (m : Nat) (u : Shelf) : Frame where
  G := u.marks
  r := u.rigid
  a := m
  b := m+1
  pivot := m
  tickets := []

def Aligned (m : Nat) (r : Int) (u : Shelf) (f : Frame) : Prop :=
  f.a=A r+1 ∧ f.b=B m r-1 ∧ ∀ j, (j≤A r ∨ B m r≤j) →
    f.G j=u.marks j ∧ (f.r j ↔ u.rigid j)

def Matches (v u : Shelf) (j i : Int) : Prop :=
  v.marks j = u.marks i ∧ (v.rigid j ↔ u.rigid i)

def Complete (m : Nat) (r : Int) (c : Checkpoint) (u : Shelf) (j : Int) (left : Bool) : Prop :=
  u.rigid j ∧ ∀ k : Nat, k≤2*m+1 →
    let x := j-(r-1)-k
    let y := (k:Int)-j-(r-1)
    prof (2*m+1) k c.pos r j ≤
      edge (if left then x else y) (if left then y else x) (u.marks j k)

def Free (m : Nat) (r : Int) (c : Checkpoint) (u : Shelf) (j p : Int) : Prop :=
  ¬u.rigid p ∧ ∀ k : Nat, k≤2*m+1 →
    prof (2*m+1) k c.pos r j ≤ roof (j-r-k) ((k:Int)-j-r) 0 (u.marks p k)

/-- Exactly the two exterior certificates and the indexing of later
    imports. Complete sides consume one import, pending sides two. -/
structure Supply (m : Nat) (r : Int) (c d : Checkpoint) (u v : Shelf) : Prop where
  readyL : c.rem (A r-1)=r-1 → Complete m r c u (A r) true
  readyR : c.rem (B m r)=r-1 → Complete m r c u (B m r) false
  waitL : c.rem (A r-1)=r →
    Free m r c u (A r) (A r) ∧ Free m (r-1) d u (A r) (A r-1)
  waitR : c.rem (B m r)=r →
    Free m r c u (B m r) (B m r) ∧ Free m (r-1) d u (B m r) (B m r+1)
  shiftL : ∀ j, j<A r → Matches v u j (if c.rem (A r-1)=r then j-1 else j)
  shiftR : ∀ j, B m r<j → Matches v u j (if c.rem (B m r)=r then j+1 else j)

variable {m : Nat} {r j p : Int} {c x d z : Checkpoint} {u v : Shelf} {f g : Frame}

theorem Aligned.ends (a : Aligned m r u f) :
    f.a-1=A r ∧ f.b+1=B m r ∧ f.a-2=A r-1 ∧ f.b+2=B m r+1 := by
  obtain ⟨l,b,_⟩ := a; omega

theorem Aligned.left (a : Aligned m r u f) (l : Complete m r c u (A r) true) :
    f.r (f.a-1) ∧ ∀ k : Nat, k≤2*m+1 →
      LeadL f (r-1) k (prof (2*m+1) k c.pos (r-1+1)) := by
  obtain ⟨m1,q⟩ := a.2.2 (A r) (Or.inl (Int.le_refl _))
  refine ⟨by rw [a.ends.1]; exact q.mpr l.1,?_⟩
  intro k hk
  unfold LeadL
  simp only [a.ends.1,m1,show r-1+1=r by omega]
  exact l.2 k hk

theorem Aligned.right (a : Aligned m r u f) (l : Complete m r c u (B m r) false) :
    f.r (f.b+1) ∧ ∀ k : Nat, k≤2*m+1 →
      LeadR f (r-1) k (prof (2*m+1) k c.pos (r-1+1)) := by
  obtain ⟨m1,q⟩ := a.2.2 (B m r) (Or.inr (Int.le_refl _))
  refine ⟨by rw [a.ends.2.1]; exact q.mpr l.1,?_⟩
  intro k hk
  unfold LeadR
  simp only [a.ends.2.1,m1,show r-1+1=r by omega]
  exact l.2 k hk

theorem Aligned.free {h : Int} (a : Aligned m r u f)
    (ext : p≤A r ∨ B m r≤p) (w : Free m h c u j p) :
    ¬f.r p ∧ ∀ k : Nat, k≤2*m+1 →
      Import f h k j p (prof (2*m+1) k c.pos h) := by
  obtain ⟨m1,q⟩ := a.2.2 p ext
  refine ⟨fun h => w.1 (q.mp h),?_⟩
  intro k hk
  unfold Import
  rw [m1]
  exact w.2 k hk

open PaidLineage in
theorem outer {F : Route} {P : Flags} {a b dl dr i : Int}
    (e : (j<a ∧ i=j+dl ∧ a≤b) ∨ (b<j ∧ i=j+dr ∧ a≤b)) :
    Carry f.G (Extend F a b dl dr) j = f.G i ∧
    (ExtendFlags f.r P a b dl dr j ↔ f.r i) := by
  constructor
  · funext k; apply propext
    constructor
    · rintro ⟨x,w,u⟩
      have eq : x=i := by unfold Extend at w; omega
      subst x; exact u
    · intro h
      refine ⟨i,?_,h⟩
      rcases e with ⟨l,z,_⟩ | ⟨l,z,_⟩
      · exact Or.inl ⟨l,z⟩
      · exact Or.inr (Or.inr ⟨l,z⟩)
  · rcases e with ⟨l,z,bad⟩ | ⟨l,z,bad⟩
    · subst i; simp [ExtendFlags,l,show ¬a≤j by omega,show ¬ b<j by omega]
    · subst i; simp [ExtendFlags,l,show ¬j≤b by omega,show ¬ j<a by omega]

open PaidLineage in
theorem advance (s : Supply m r c d u v) (a : Aligned m r u f) (rm : r≤m)
    {F : Route} {P : Flags} {dl dr : Int}
    (ga : g.a=f.a-1) (gb : g.b=f.b+1)
    (G : g.G=Carry f.G (Extend F (f.a-1) (f.b+1) dl dr))
    (R : g.r=ExtendFlags f.r P (f.a-1) (f.b+1) dl dr)
    (l : dl=if c.rem (A r-1)=r then -1 else 0)
    (w : dr=if c.rem (B m r)=r then 1 else 0) :
    Aligned m (r-1) v g := by
  obtain ⟨a1,b1,_,_⟩ := a.ends
  have span : A r≤B m r := by unfold A B; omega
  have low : A (r-1)=A r-1 := rfl
  have high : B m (r-1)=B m r+1 := by unfold B; omega
  refine ⟨by omega,by omega,?_⟩
  intro j e
  rw [G,R,a1,b1]
  rcases e with h|h
  · have t := s.shiftL j (by omega)
    rw [show (if c.rem (A r-1)=r then j-1 else j)=j+dl by omega] at t
    have y := a.2.2 (j+dl) (by omega)
    obtain ⟨k,o⟩ := outer (f:=f) (F:=F) (P:=P) (a:=A r) (b:=B m r)
      (dr:=dr) (dl:=dl) (j:=j) (i:=j+dl) (Or.inl ⟨by omega,rfl,span⟩)
    exact ⟨k.trans (y.1.trans t.1.symm),o.trans (y.2.trans t.2.symm)⟩
  · have t := s.shiftR j (by omega)
    rw [show (if c.rem (B m r)=r then j+1 else j)=j+dr by omega] at t
    have y := a.2.2 (j+dr) (by omega)
    obtain ⟨k,o⟩ := outer (f:=f) (F:=F) (P:=P) (a:=A r) (b:=B m r)
      (dr:=dr) (dl:=dl) (j:=j) (i:=j+dr) (Or.inr ⟨by omega,rfl,span⟩)
    exact ⟨k.trans (y.1.trans t.1.symm),o.trans (y.2.trans t.2.symm)⟩

theorem Supply.run (s : Supply m r c d u v) (a : Aligned m r u f) (rm : r≤m)
    (win : Interval m r c x d) :
    ∃ g e, Physical (2*m+1) f (r-1) c.pos d.pos g e ∧ Aligned m (r-1) v g := by
  obtain ⟨l,b,la,ba⟩ := a.ends
  cases win.shape rm with
  | @meeting X Y i t L R li ib left right endShot =>
    obtain ⟨rL,iL⟩ := a.left (s.readyL L)
    obtain ⟨rR,iR⟩ := a.right (s.readyR R)
    have remote := win.remote rm (A r) (B m r) (by omega) (by omega)
        (fun _ => L) (fun _ => R)
    refine ⟨complete f i t,charge t,.meeting i t (by omega) (by omega) rL rR iL iR
        (X:=X) (Y:=Y) (Z:=x.pos) ?_ ?_ endShot ?_,?_⟩
    · rw [l]; exact left
    · rw [b]; exact right
    · rw [l,b]; exact remote
    · exact advance s a rm (F:=PaidLineage.Meet f.r i t) (P:=PaidLineage.Paid f.r i t)
        (dl:=0) (dr:=0) rfl rfl rfl rfl (by omega) (by omega)
  | pendingR L R left =>
    obtain ⟨rL,iL⟩ := a.left (s.readyL L)
    obtain ⟨p,q⟩ := s.waitR R
    obtain ⟨p1,p2⟩ := a.free (by omega) p
    obtain ⟨q1,q2⟩ := a.free (by omega) q
    refine ⟨right f,0,.pendingR (X:=x.pos) rL ?_ ?_ iL ?_ ?_ ?_ ?_,?_⟩
    · rw [b]; exact p1
    · rw [ba]; exact q1
    · rw [b,show r-1+1=r by omega]; exact p2
    · rw [b,ba]; exact q2
    · rw [l,b]; exact left
    · exact win.remote rm _ _ (by omega) (by omega) (fun _ => L) (by intro; omega)
    · exact advance s a rm (F:=PaidLineage.LR f.r) (P:=fun j => f.r (j+1))
        (dl:=0) (dr:=1) rfl rfl rfl rfl (by omega) (by omega)
  | pendingL L R right =>
    obtain ⟨rR,iR⟩ := a.right (s.readyR R)
    obtain ⟨p,q⟩ := s.waitL L
    obtain ⟨p1,p2⟩ := a.free (by omega) p
    obtain ⟨q1,q2⟩ := a.free (by omega) q
    refine ⟨left f,0,.pendingL (X:=x.pos) rR ?_ ?_ iR ?_ ?_ ?_ ?_,?_⟩
    · rw [l]; exact p1
    · rw [la]; exact q1
    · rw [l,show r-1+1=r by omega]; exact p2
    · rw [l,la]; exact q2
    · rw [b,l]; exact right
    · exact win.remote rm _ _ (by omega) (by omega) (by intro; omega) (fun _ => R)
    · exact advance s a rm (F:=PaidLineage.RL f.r) (P:=fun j => f.r (j-1))
        (dl:=-1) (dr:=0) rfl rfl rfl rfl (by omega) (by omega)

#print axioms advance
#print axioms Supply.run
end PaidDeck
