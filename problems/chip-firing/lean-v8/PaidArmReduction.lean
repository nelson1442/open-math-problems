import PaidRecords
import PaidReduction
namespace PaidArmReduction
open PaidChain PaidArm PaidProfile PaidTerminal PaidGeometry PaidDeck PaidLineage PaidSlots
  PaidBudget PaidHistory PaidUpper PaidRecords PaidSwitch PaidSlice PaidNormalize
open scoped Classical
variable {m : Nat} {C : Track} {r j : Int} {e : Point} {l : Bool}

theorem lead (C : Track) (l : Bool) (v : r<m) :
    addr m C r (gap m ⟨r,l,false⟩) = slot m C ⟨r,l,false⟩ := by
  cases l <;> simp [addr,gap,A,B,slot,height,bit] <;> omega

theorem replace (C : Track) (l : Bool) (v : r<m) :
    addr m C r (if l then A r-1 else B m r+1) = slot m C ⟨r,l,true⟩ := by
  cases l <;> simp [addr,A,B,slot,height,bit,v] <;> omega

theorem central (C : Track) (l : Bool) (h : 0<m) :
    addr m C ((m:Int)-1) (if l then m else (m:Int)+1) = slot m C ⟨m,l,true⟩ := by
  have d := PaidSlots.advance m C l (r:=(m:Int)) (by omega)
  simp [PaidSlots.extra,bit] at d
  cases l <;> simp [addr,slot,height,bit] <;> omega

theorem supply (p : Chain m C) (q : Limits m C) (r : Int) (lo : 0<r) (hi : r<m) :
    Supply m r (C r) (C (r-1)) (shelf m C r) (shelf m C (r-1)) := by
  have pre (l : Bool) : occurs m C ⟨r,l,false⟩ := ⟨lo,by change r≤m; omega,hi⟩
  have post (l : Bool) (x : pending m C r l) : occurs m C ⟨r,l,true⟩ :=
    ⟨lo,by change r≤m; omega,Or.inr x⟩
  constructor
  · intro u
    have g : ¬pending m C r true := by
      simp only [pending,exterior,Bool.false_eq_true,if_false,if_true]
      omega
    have s := PaidRecords.complete (e:=⟨r,true,false⟩) p q (pre true) ⟨rfl,g⟩ (lead C true hi)
    simp only [gap,Bool.false_eq_true,if_false,if_true] at s
    exact s
  · intro u
    have g : ¬pending m C r false := by
      simp only [pending,exterior,Bool.false_eq_true,if_false,if_true]
      omega
    have s := PaidRecords.complete (e:=⟨r,false,false⟩) p q (pre false) ⟨rfl,g⟩ (lead C false hi)
    simp only [gap,Bool.false_eq_true,if_false,if_true] at s
    exact s
  · intro y
    have h : pending m C r true := y
    have s := PaidRecords.free (e:=⟨r,true,false⟩) p q (pre true) (fun z => z.2 h) (lead C true hi)
    have t := PaidRecords.free (e:=⟨r,true,true⟩) p q (post true h) (by simp [isB0]) (replace C true hi)
    simp only [ht,gap,Bool.false_eq_true,if_false,if_true] at s t
    exact ⟨s,t⟩
  · intro y
    have h : pending m C r false := y
    have s := PaidRecords.free (e:=⟨r,false,false⟩) p q (pre false) (fun z => z.2 h) (lead C false hi)
    have t := PaidRecords.free (e:=⟨r,false,true⟩) p q (post false h) (by simp [isB0]) (replace C false hi)
    simp only [ht,gap,Bool.false_eq_true,if_false,if_true] at s t
    exact ⟨s,t⟩
  · intro i x
    apply matched
    have a := PaidSlots.advance m C true lo
    simp [PaidSlots.extra,bit,hi,pending,exterior] at a
    unfold A at *
    unfold addr; omega
  · intro i x
    apply matched
    have a := PaidSlots.advance m C false lo
    simp [PaidSlots.extra,bit,hi,pending,exterior] at a
    unfold B at *
    unfold addr; omega

theorem first (p : Chain m C) (q : Limits m C) (h : 0<m) :
    Free m ((m:Int)-1) (C ((m:Int)-1)) (shelf m C ((m:Int)-1)) m m ∧
    Free m ((m:Int)-1) (C ((m:Int)-1)) (shelf m C ((m:Int)-1)) ((m:Int)+1) ((m:Int)+1) := by
  have w (l : Bool) : occurs m C ⟨m,l,true⟩ :=
    ⟨by change 0<(m:Int); omega,Int.le_refl _,Or.inl rfl⟩
  have s := PaidRecords.free (e:=⟨m,true,true⟩) p q (w true) (by simp [isB0]) (central C true h)
  have t := PaidRecords.free (e:=⟨m,false,true⟩) p q (w false) (by simp [isB0]) (central C false h)
  simp only [ht,gap,A,B,Bool.false_eq_true,if_false,if_true] at s t
  rw [show 2*(m:Int)-m+1=(m:Int)+1 by omega] at t
  exact ⟨s,t⟩

theorem bound (p : Chain m C) (q : Limits m C) (s : Comparisons m C) (h : 0<m)
    {π : Nat → Nat} (perm : IsPermutation π (2*m+1))
    (endpos : ∀ i, i<2*m+1 → (C 0).pos (π i)=i) :
    inversions π (2*m+1) ≤ m := by
  obtain ⟨l,b⟩ := first p q h
  let f := initialFrame m (shelf m C ((m:Int)-1))
  have sound : Sound f := by
    refine ⟨by change (m:Int)≤(m:Int)+1; omega,ordered s (by omega) (by omega),single s _,?_⟩
    intro j a c t
    change (m:Int)≤j at a
    change j≤(m:Int)+1 at c
    rcases (show j=m ∨ j=(m:Int)+1 by omega) with w|w
    · subst j; exact (l.1 t).elim
    · subst j; exact (b.1 t).elim
  obtain ⟨g,d,u,_⟩ := layers_of_chain p (shelf m C) (supply p q) (m-1) (by omega)
  rw [show (m:Int)-1-↑(m-1:Nat)=0 by omega] at u
  refine (from_layers sound rfl rfl rfl h ?_ u perm endpos).2
  intro k sk
  rw [show ((m-1:Nat):Int)=(m:Int)-1 by omega]
  unfold Initial
  rw [show ((m-1:Nat):Int)=(m:Int)-1 by omega]
  exact ⟨l.2 k sk,b.2 k sk⟩

/-- The unresolved physical statements refer only to population counts
    in exterior rays and to the order of their exact saturation ranks.
    There is no hidden certificate, interior or terminal estimate. -/
def ArmTheorem (m : Nat) := ∀ C, Chain m C → Limits m C ∧ Comparisons m C

theorem reduction (hm : 0<m) (a : ArmTheorem m)
    {T : PaidPhysical.Conf} {shots : List Shot} {π : Nat → Nat}
    (u : Path m T shots) (perm : IsPermutation π (2*m+1))
    (settled : ∀ i, i<2*m+1 → T (π i)=i) :
    inversions π (2*m+1) ≤ m := by
  obtain ⟨es,w,_,_⟩ := normal_halt u (PaidReduction.settled_halts perm settled)
  let d : Checkpoint := ⟨T,fun _ => 0,es⟩
  have uk : At m 0 d := Cut.finish w
  obtain ⟨C,eq,p⟩ := PaidChain.trace uk
  obtain ⟨q,s⟩ := a C p
  exact bound p q s hm perm (by rw [eq]; exact settled)

#print axioms supply
#print axioms first
#print axioms bound
#print axioms reduction
end PaidArmReduction
