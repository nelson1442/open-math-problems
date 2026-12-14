import PaidDeck
namespace PaidReduction
open PaidPhysical PaidMass PaidClock PaidSwitch PaidNormalize PaidBudget PaidUpper
  PaidHistory PaidSlice PaidShape PaidGeometry PaidDeck PaidTerminal
open scoped Classical

abbrev Book := Int → Shelf

def seed (m : Nat) (book : Book) := initialFrame m (book ((m:Int)-1))

def First (m : Nat) (book : Book) (S : Conf) : Prop :=
  ∀ k : Nat, k≤2*m+1 → Initial (seed m book) m k (prof (2*m+1) k S (m-1 : Nat))

/-- The open, boundary-only obligation: initial marks in order with
    free central slots, their two initial bounds at the post-O(1) cut,
    and imports on later exterior boundaries. Only cuts of one fixed
    normalized path are considered. -/
structure Imports (m : Nat) (z : Checkpoint) (book : Book) : Prop where
  order : PaidLineage.Ordered (book ((m:Int)-1)).marks
  singleton : PaidLineage.Width (book ((m:Int)-1)).marks (book ((m:Int)-1)).rigid
  clearL : ¬ (book ((m:Int)-1)).rigid m
  clearR : ¬ (book ((m:Int)-1)).rigid ((m:Int)+1)
  first : ∀ c, earlier c z → At m ((m:Int)-1) c → First m book c.pos
  supply : ∀ r : Int, 0<r → r<m → ∀ c x d, earlier d z → Interval m r c x d →
    Supply m r c d (book r) (book (r-1))

variable {m n : Nat} {T : Conf} {z d : Checkpoint} {book : Book}
  {π : Nat → Nat} {shots : List Shot}

theorem Imports.sound (u : Imports m z book) : Sound (seed m book) := by
  refine ⟨by change (m:Int)≤(m:Int)+1; omega,u.order,u.singleton,?_⟩
  intro j a b t
  change (m:Int)≤j at a
  change j≤(m:Int)+1 at b
  change (book ((m:Int)-1)).rigid j at t
  rcases (show j=m ∨ j=(m:Int)+1 by omega) with h|h
  · rw [h] at t; exact (u.clearL t).elim
  · rw [h] at t; exact (u.clearR t).elim

theorem Imports.layers (u : Imports m z book) (t : Nat) (short : t<m)
    (w : earlier d z) (p : At m ((m:Int)-1-t) d) :
    ∃ S f b, First m book S ∧
      Layers (2*m+1) (seed m book) S f t b ((m:Int)-1-t) d.pos ∧
      Aligned m ((m:Int)-1-t) (book ((m:Int)-1-t)) f := by
  induction t generalizing d with
  | zero =>
    rw [show (m:Int)-1-↑(0:Nat)=(m:Int)-1 by omega] at p ⊢
    refine ⟨_,_,_,u.first d w p,.start _,?_,?_,?_⟩
    · change (m:Int)=A ((m:Int)-1)+1; unfold A; omega
    · change (m:Int)+1=B m ((m:Int)-1)-1; unfold B; omega
    · exact fun _ _ => ⟨rfl,Iff.rfl⟩
  | succ t ih =>
    let r := (m:Int)-1-(t:Int)
    have step : (m:Int)-1-↑(t+1)=r-1 := by unfold r; omega
    rw [step] at p ⊢
    have small : r<m := by unfold r; omega
    have big : 0<r := by unfold r; omega
    obtain ⟨c,x,win⟩ := prior p (by omega)
    obtain ⟨S,f,b,g,ls,a⟩ := ih (d:=c) (by omega) (win.precedes.trans w) win.enter
    obtain ⟨f',e,v,b'⟩ := (u.supply r big small c x d w win).run a (by omega) win
    refine ⟨S,f',b+e,g,.next ?_ v,b'⟩
    rw [show r-1+1=r by omega]
    exact ls

theorem Imports.upper (u : Imports m z book) (p : At m 0 z)
    (hm : 0<m) (perm : IsPermutation π (2*m+1))
    (settled : ∀ i, i<2*m+1 → z.pos (π i)=i) :
    inversions π (2*m+1) ≤ m := by
  have e : (m:Int)-1-↑(m-1:Nat)=0 := by omega
  obtain ⟨S,f,b,g,l,_⟩ := u.layers (m-1) (by omega) (earlier.refl z) (by rw [e]; exact p)
  rw [e] at l
  exact (from_layers u.sound rfl rfl rfl hm g l perm settled).2

theorem settled_halts (perm : IsPermutation π n) (settled : ∀ i, i<n → T (π i)=i) :
    Halted n T := by
  intro j
  unfold mass
  rw [reindex perm]
  apply sum_single
  · intro i _
    change atSite T j (π i) ≤ 1
    unfold atSite; omega
  · intro i l il hl p q
    change 0 < atSite T j (π i) at p
    change 0 < atSite T j (π l) at q
    unfold atSite at p q
    rw [settled i (by omega)] at p
    rw [settled l hl] at q
    omega

def BoundaryTheorem (m : Nat) : Prop :=
  ∀ T es, Schedule m T (fun _ => 0) es → ∃ book, Imports m ⟨T,fun _ => 0,es⟩ book

/-- Arbitrary legal history from the origin, specified by its labelled
    shot list. No normalization, odometer, terminal discrepancy bound,
    paid budget, or extremal restriction is among the assumptions. -/
theorem reduction (hm : 0<m) (B : BoundaryTheorem m)
    (u : Path m T shots) (perm : IsPermutation π (2*m+1))
    (settled : ∀ i, i<2*m+1 → T (π i)=i) :
    inversions π (2*m+1) ≤ m := by
  obtain ⟨es,q,_,_⟩ := normal_halt u (settled_halts perm settled)
  obtain ⟨book,w⟩ := B _ _ q
  exact w.upper (Cut.finish q) hm perm settled

#print axioms Imports.layers
#print axioms Imports.upper
#print axioms settled_halts
#print axioms reduction
end PaidReduction
