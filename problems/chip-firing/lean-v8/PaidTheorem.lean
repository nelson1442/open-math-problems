import PaidCross
namespace PaidTheorem
open PaidCross PaidPriority PaidShield PaidDivider PaidHub PaidPole PaidTwins PaidInterior PaidGlide PaidField PaidOpening PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}
variable {x₀ x₁ i₀ : Nat}

theorem classify (u : Chain m C) (s : occurs m C e) (v : Record m C e k) :
    Even m k e.left C ∨ Threat m k e.left C := by
  by_cases a : isC m C e
  · exact Or.inr (threatened u s a v)
  exact Or.inl (from_even u s a v)

theorem across (u : Chain m C) : Across m C := by
  intro e f s t left right k K v w
  have a := classify u s v
  have b := classify u t w
  rw [left] at a;rw [right] at b
  apply Classical.byContradiction;intro bad
  have r : rank (2*m+1) k false<rank (2*m+1) K false := by simp [rank];omega
  have n : rank (2*m+1) K true<rank (2*m+1) k true := by simp [rank];omega
  rcases a with x|x <;>rcases b with y|y
  · have j := x.parity
    have d := y.parity
    apply PaidPole.clash u y x
    simp [rank] at j d
    change (m:Int)<D m K false+D m k true
    omega
  · exact PaidCross.mixed u y x r
  · exact PaidCross.mixed u x y n
  · exact PaidCross.odd u y x r

/-- HMP odd-labelled inversion bound. Labels and terminal indices are
    zero-based; sites are translated by m so the initial stack is at m.
    Any choice of pair and any legal interleaving are allowed. -/
theorem odd_inversions {m : Nat} {T : Conf} {shots : List Shot} {π : Nat → Nat}
    (u : Path m T shots) (perm : PaidTerminal.IsPermutation π (2*m+1))
    (settled : ∀ i, i<2*m+1 → T (π i)=i) :
    PaidTerminal.inversions π (2*m+1) ≤ m := by
  by_cases hm : 0<m
  · exact PaidSide.reduction hm (fun _ p => across p) u perm settled
  have z : m=0 := by omega
  subst m
  simp [PaidTerminal.inversions,PaidTerminal.downs,PaidTerminal.total]

#print axioms across
#print axioms odd_inversions
end PaidTheorem
