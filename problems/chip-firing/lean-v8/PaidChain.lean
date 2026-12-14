import PaidDeck
namespace PaidChain
open PaidMass PaidClock PaidSwitch PaidGeometry PaidSlice PaidPhysical PaidTerminal
  PaidProfile PaidBudget PaidDeck PaidUpper PaidHistory
abbrev Track := Int → Checkpoint

/-- One actual nested sequence of cuts. A partial core batch cannot be
    substituted at one boundary while keeping the later sequence fixed. -/
structure Chain (m : Nat) (C : Track) : Prop where
  done : At m 0 (C 0)
  step : ∀ r : Int, 0<r → r≤m → ∃ x, Interval m r (C r) x (C (r-1))

variable {m : Nat} {C : Track} {z : Checkpoint} {r j : Int}

theorem trace (u : At m 0 z) : ∃ C : Track, C 0=z ∧ Chain m C := by
  suffices aux : ∀ h : Nat, h≤m → ∃ C : Track, C 0=z ∧ At m h (C h) ∧
      ∀ r : Int, 0<r → r≤h → ∃ x, Interval m r (C r) x (C (r-1)) by
    obtain ⟨C,e,_,w⟩ := aux m (by omega)
    exact ⟨C,e,by rw [e]; exact u,w⟩
  intro h
  induction h with
  | zero => exact fun _ => ⟨fun _ => z,rfl,u,fun _ _ _ => by omega⟩
  | succ h ih =>
    intro hm
    obtain ⟨C,start,past,w⟩ := ih (by omega)
    let r := ((h+1:Nat):Int)
    have eq : r-1=(h:Int) := by unfold r; omega
    have newc : At m (r-1) (C h) := by rw [eq]; exact past
    obtain ⟨c,x,a⟩ := prior newc (by unfold r; omega)
    let D : Track := fun i => if i=r then c else C i
    have same (i : Int) (l : i<r) : D i=C i := if_neg (by omega)
    have atR : D r=c := if_pos rfl
    refine ⟨D,(same 0 (by omega)).trans start,?_,?_⟩
    · change At m r (D r)
      rw [atR]; exact a.enter
    · intro k pos small
      by_cases e : k=r
      · subst k; rw [atR,same _ (by omega),eq]
        exact ⟨x, a⟩
      · rw [same k (by omega),same (k-1) (by omega)]
        exact w k pos (by omega)

theorem Chain.cut (p : Chain m C) (lo : 0≤r) (hi : r≤m) : At m r (C r) := by
  by_cases e : r=0
  · rw [e]; exact p.done
  · obtain ⟨_,i⟩ := p.step r (by omega) hi
    exact i.enter

private theorem wzero (i : Nat) : wt 0 i=1 := by simp [wt,PaidGapTransfers.delta]

theorem center_prefix (n m : Nat) (j : Int) :
    val n 0 (center m) j = if m<j then (n:Int) else 0 := by
  unfold val
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,cost,center,wzero]
    omega

theorem start_prefix (m : Nat) (j : Int) (lo : 0<j) (hi : j≤2*(m:Int)) :
    val (2*m+1) 0 (center m) j = j + initial m (j-1) - initial m j := by
  rw [center_prefix]
  unfold initial
  by_cases small : j≤m
  · have h := tri_up (j-1) (by omega)
    rw [show j-1+1=j by omega] at h
    rw [show width m j=j by unfold width; omega,
        show width m (j-1)=j-1 by unfold width; omega]
    omega
  · have h := tri_up (2*(m:Int)-j) (by omega)
    rw [show width m j=2*(m:Int)-j by unfold width; omega,
        show width m (j-1)=2*(m:Int)-j+1 by unfold width; omega]
    omega

theorem prefix_size {S R es} (p : Schedule m S R es) (lo : 0<j) (hi : j≤2*(m:Int)) :
    val (2*m+1) 0 S j = j+R (j-1)-R j := by
  induction p with
  | start => exact start_prefix _ _ lo hi
  | @next S T R es e _ u _ _ ih =>
    unfold drop
    obtain ⟨l,h⟩ := u.transfer (k:=0)
    rw [wzero] at l h
    by_cases a : j=e.site
    · subst j; omega
    by_cases b : j=e.site+1
    · subst j; omega
    have s := u.same (i:=j) (k:=0) (by omega)
    omega

/-- Reconstruction on one exact cut-chain. Only the two incoming gap
    certificates and their future indexing are required at each step. -/
theorem layers_of_chain (p : Chain m C) (v : Int → Shelf)
    (w : ∀ r : Int, 0<r → r<m → Supply m r (C r) (C (r-1)) (v r) (v (r-1)))
    (t : Nat) (short : t<m) :
    ∃ f b, Layers (2*m+1) (initialFrame m (v ((m:Int)-1))) (C ((m:Int)-1)).pos
      f t b ((m:Int)-1-t) (C ((m:Int)-1-t)).pos ∧
      Aligned m ((m:Int)-1-t) (v ((m:Int)-1-t)) f := by
  induction t with
  | zero =>
    rw [show (m:Int)-1-↑(0:Nat)=(m:Int)-1 by omega]
    refine ⟨_,_,.start _,?_,?_,?_⟩
    · change (m:Int)=A ((m:Int)-1)+1; unfold A; omega
    · change (m:Int)+1=B m ((m:Int)-1)-1; unfold B; omega
    · exact fun _ _ => ⟨rfl,Iff.rfl⟩
  | succ t ih =>
    let r := (m:Int)-1-(t:Int)
    have step : (m:Int)-1-↑(t+1)=r-1 := by unfold r; omega
    rw [step]
    have small : r<m := by unfold r; omega
    have big : 0<r := by unfold r; omega
    obtain ⟨x,win⟩ := p.step r big (by omega)
    obtain ⟨f,b,ls,a⟩ := ih (by omega)
    obtain ⟨f',e,y,b'⟩ := (w r big small).run a (by omega) win
    refine ⟨f',b+e,.next ?_ y,b'⟩
    rw [show r-1+1=r by omega]
    exact ls

#print axioms trace
#print axioms prefix_size
#print axioms layers_of_chain
end PaidChain
