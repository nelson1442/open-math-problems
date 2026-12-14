import PaidMix
namespace PaidOrdered
open PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

def oriented (e : Point) (k t : Nat) : Prop := if e.left then k≤t else t≤k

theorem even_first (u : Chain m C) (s : occurs m C e) (t : occurs m C f)
    (b : ¬isC m C e) (side : e.left=f.left) (ord : time f<time e)
    (z : Record m C e k) (v : Record m C f K) : oriented e k K := by
  have low : rank (2*m+1) K f.left≤rank (2*m+1) k e.left := by
    by_cases g : isC m C f
    · exact even_then_odd u s t b g side ord z v
    · exact PaidEdge.both u s t b g side ord z v
  rw [← side] at low
  unfold rank at low
  unfold oriented
  cases e1 : e.left <;> simp [e1] at low ⊢ <;> omega

structure Needs (m : Nat) (C : Track) : Prop where
  odd : ∀ e f, occurs m C e → occurs m C f → isC m C e → e.left=f.left → time f<time e →
    ∀ k t, Record m C e k → Record m C f t → oriented e k t
  across : ∀ e f, occurs m C e → occurs m C f → e.left=true → f.left=false →
    ∀ k t, Record m C e k → Record m C f t → t≤k

theorem reduction (hm : 0<m) (a : ∀ C, Chain m C → Needs m C)
    {T : Conf} {shots : List Shot} {π : Nat → Nat}
    (u : Path m T shots) (perm : PaidTerminal.IsPermutation π (2*m+1))
    (settled : ∀ i, i<2*m+1 → T (π i)=i) :
    PaidTerminal.inversions π (2*m+1) ≤ m := by
  refine PaidSingle.reduction hm ?_ u perm settled
  intro C p
  refine ⟨?_,(a C p).across⟩
  intro e f s t side ord k K z v
  by_cases h : isC m C e
  · exact (a C p).odd e f s t h side ord _ _ z v
  · exact even_first p s t h side ord z v

#print axioms even_first
#print axioms reduction
end PaidOrdered
