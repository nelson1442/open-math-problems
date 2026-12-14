import PaidPhysical
namespace PaidPass
open PaidTerminal PaidProfile PaidScan PaidPhysical

def gap (rev : Bool) (i : Int) : Int := if rev then -i else i
def site (rev : Bool) (i : Int) : Int := if rev then -i-1 else i

/-- A literal two-chip sweep. rev=true reads the gaps in reverse.
    The fired site lies between gaps j and j+1 in this orientation. -/
inductive Pass (n : Nat) (rev : Bool) (a : Int) (S : Conf) : Int → Conf → Prop
  | start : Pass n rev a S a S
  | next {i X T} : Pass n rev a S i X → Pair n (site rev i) X T →
      Pass n rev a S (i+1) T

abbrev LR (n : Nat) (a i : Int) (S T : Conf) := Pass n false a S i T
abbrev RL (n : Nat) (b i : Int) (S T : Conf) := Pass n true (-b) S (-i) T

variable {n k : Nat} {rev : Bool} {a b i j h : Int} {S X T : Conf} {P W : Profile}

theorem pSame (u : Pair n (site rev i) S T) (out : j<i ∨ i+1<j) :
    val n k T (gap rev j) = val n k S (gap rev j) := by
  apply u.same
  cases rev <;> simp [gap,site] <;> omega

theorem pExact (u : Pair n (site rev i) S T) :
    val n k T (gap rev i) =
      max (val n k S (gap rev i)) (val n k S (gap rev (i+1))) - 1 ∧
    val n k T (gap rev (i+1)) = val n k T (gap rev i) := by
  obtain ⟨l,r⟩ := u.exact (k:=k)
  cases rev with
  | false => exact ⟨l,r⟩
  | true =>
    simp only [gap,site,if_true,show -i-1+1= -i by omega,show -(i+1)= -i-1 by omega] at *
    omega

theorem Pass.span (p : Pass n rev a S i T) : a≤i := by
  induction p with
  | start => omega
  | next _ _ ih => omega

theorem Pass.preserve (p : Pass n rev a S i T) (out : j<a ∨ i<j) :
    val n k T (gap rev j) = val n k S (gap rev j) := by
  induction p with
  | start => rfl
  | next q u ih =>
    have ab := q.span
    rw [pSame u (by omega : j<_ ∨ _<j)]
    exact ih (by omega)

theorem Pass.tip (p : Pass n rev a S i T) :
    val n k T (gap rev i) =
      if i=a then val n k S (gap rev a) else val n k T (gap rev (i-1)) := by
  cases p with
  | start => simp
  | @next j X T q u =>
    have ab := q.span
    rw [if_neg (show j+1≠a by omega), show j+1-1=j by omega]
    exact (pExact u).2

theorem Pass.value (p : Pass n rev a S i T) (l : a≤j) (r : j<i) :
    val n k T (gap rev j) =
      max (if j=a then val n k S (gap rev a) else val n k T (gap rev (j-1)))
          (val n k S (gap rev (j+1))) - 1 := by
  induction p with
  | start => omega
  | @next u X T q w ih =>
    rw [pSame w (j:=j-1) (by omega)]
    by_cases e : j=u
    · subst j
      rw [(pExact w).1,q.tip,q.preserve (j:=u+1) (by omega)]
    · rw [pSame w (j:=j) (by omega)]
      exact ih (by omega)

theorem Pass.scalar (p : Pass n rev a S i T)
    (I : ∀ j, a≤j → j≤i → P (gap rev j)=val n k S (gap rev j)-(h+1))
    (O : ∀ j, a≤j → j<i → W (gap rev j)=val n k T (gap rev j)-h) :
    SweepLR (fun j => P (gap rev j)) (fun j => W (gap rev j)) a i ∧
    front (fun j => P (gap rev j)) (fun j => W (gap rev j)) a i =
      val n k T (gap rev i)-h := by
  have ab := p.span
  constructor
  · intro j hj hji
    have now := p.value (k:=k) hj hji
    have src := I (j+1) (by omega) (by omega)
    have tgt := O j hj hji
    simp only [front]
    by_cases e : j=a
    · have init := I a (by omega) ab
      rw [if_pos e] at now ⊢
      omega
    · have pr := O (j-1) (by omega) (by omega)
      rw [if_neg e] at now ⊢
      omega
  · have now := p.tip (k:=k)
    simp only [front]
    by_cases e : i=a
    · have init := I a (by omega) ab
      rw [if_pos e] at now ⊢
      omega
    · have pr := O (i-1) (by omega) (by omega)
      rw [if_neg e] at now ⊢
      omega

theorem scalarLR (p : LR n a i S T)
    (I : ∀ j, a≤j → j≤i → P j=val n k S j-(h+1))
    (O : ∀ j, a≤j → j<i → W j=val n k T j-h) :
    SweepLR P W a i ∧ front P W a i = val n k T i-h :=
  p.scalar (P:=P) (W:=W) I O

theorem scalarRL (p : RL n b i S T)
    (I : ∀ j, i≤j → j≤b → P j=val n k S j-(h+1))
    (O : ∀ j, i<j → j≤b → W j=val n k T j-h) :
    SweepRL P W b i ∧ back P W b i = val n k T i-h := by
  obtain ⟨m,t⟩ := p.scalar (P:=P) (W:=W) (h:=h) (k:=k)
    (fun j a c => I (-j) (by omega) (by omega)) (fun j a c => O (-j) (by omega) (by omega))
  constructor
  · intro j a c
    have u := m (-j) (by omega) (by omega)
    simp only [gap,if_true,front,Int.neg_neg,show -(-j-1)=j+1 by omega,
      show -(-j+1)=j-1 by omega,show -j= -b ↔ j=b by omega] at u
    exact u
  · simp only [gap,if_true,front,Int.neg_neg,show -(-i-1)=i+1 by omega,
      show -i= -b ↔ i=b by omega] at t
    exact t

theorem fixedLR (p : LR n a i S T) (out : j<a ∨ i<j) :
    val n k T j = val n k S j := p.preserve out

theorem fixedRL (p : RL n b i S T) (out : j<i ∨ b<j) :
    val n k T j = val n k S j := by
  have t := p.preserve (k:=k) (j:= -j) (by omega)
  simpa [gap] using t

#print axioms Pass.value
#print axioms Pass.scalar
#print axioms scalarLR
#print axioms scalarRL
#print axioms fixedLR
#print axioms fixedRL
end PaidPass
