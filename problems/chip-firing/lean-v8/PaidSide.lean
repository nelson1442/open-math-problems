import PaidThreat
namespace PaidSide
open PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

theorem odd_first (u : Chain m C) (s : occurs m C e) (t : occurs m C f)
    (b : isC m C e) (side : e.left=f.left) (ord : time f<time e)
    (z : Record m C e k) (v : Record m C f K) : oriented e k K := by
  have a := threatened u s b z
  rw [side] at a
  by_cases c : isC m C f
  · have h := PaidThreat.unique u a (threatened u t c v)
    subst K
    unfold oriented;split <;>omega
  have hi := s.2.2
  rw [b.1] at hi
  simp only [Bool.false_eq_true,if_false] at hi
  have late : f.r<m := by unfold time at ord;omega
  have p := middle u t v c (Or.inl late)
  have le : rank (2*m+1) K f.left≤rank (2*m+1) k f.left := by
    by_cases lt : D m k f.left<D m K f.left
    · have d := reserve u a p lt
      have q : Safe m K f.left C ((m:Int)-1) := by
        unfold Safe;rw [show (m:Int)-(m-1)=1 by omega];exact d
      exact (avoid u t c v p q (by omega) (by omega)).elim
    rw [p.2.1,a.odd];omega
  rw [←side] at le
  unfold rank at le
  unfold oriented
  cases e1 : e.left <;>simp [e1] at le ⊢ <;>omega

def Across (m : Nat) (C : Track) : Prop :=
  ∀ e f, occurs m C e → occurs m C f → e.left=true → f.left=false →
    ∀ k t, Record m C e k → Record m C f t → t≤k

theorem ordered (u : Chain m C) (s : occurs m C e) (t : occurs m C f)
    (side : e.left=f.left) (ord : time f<time e)
    (z : Record m C e k) (v : Record m C f K) : oriented e k K := by
  by_cases b : isC m C e
  · exact odd_first u s t b side ord z v
  exact even_first u s t b side ord z v

theorem reduction (hm : 0<m) (a : ∀ C, Chain m C → Across m C)
    {T : Conf} {shots : List Shot} {π : Nat → Nat}
    (u : Path m T shots) (perm : PaidTerminal.IsPermutation π (2*m+1))
    (settled : ∀ i, i<2*m+1 → T (π i)=i) :
    PaidTerminal.inversions π (2*m+1) ≤ m := by
  apply PaidOrdered.reduction hm _ u perm settled
  intro C p
  exact ⟨fun _ _ s t b side ord _ _ z v => odd_first p s t b side ord z v,a C p⟩

#print axioms odd_first
#print axioms ordered
#print axioms reduction
end PaidSide
