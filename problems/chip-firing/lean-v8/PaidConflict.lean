import PaidException
namespace PaidConflict
open PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}

theorem frozen_start (g : Door m C l)
    (r : Run m c.pos c.rem (C m).pos (C m).rem)
    (s : Surplus m k l c.pos c.rem 1) : Surplus m k l (C m).pos (C m).rem 1 := by
  have z := prev g
  have p := g.pend
  have a := s.inner
  have b := s.outer
  rw [show (1:Int)-1=0 by omega] at a
  refine ⟨s.pos,s.span,by simpa using z,p,?_⟩
  rw [r.ray_fixed (by unfold debt at *;omega) (by rw [show (1:Int)-1=0 by omega];unfold debt at *;omega)]
  exact s.pop

theorem came {a b i : Nat} (p : Legal (2*m+1) (site m l t) S T a b)
    (v : i<2*m+1) (s : T i=site m l x) :
    S i=site m l x ∨ (i=inner l a b ∧ x=t-1) ∨ (i=outer l a b ∧ x=t+1) := by
  by_cases ea : i=inner l a b
  · have z := (emit p).1
    rw [← ea,s] at z
    exact Or.inr (Or.inl ⟨ea,by unfold site at z;split at z <;>omega⟩)
  by_cases eb : i=outer l a b
  · have z := (emit p).2
    rw [← eb,s] at z
    exact Or.inr (Or.inr ⟨eb,by unfold site at z;split at z <;>omega⟩)
  rw [p.move i v] at s
  left
  cases l <;>simp [inner,outer] at ea eb <;>simp [ea,eb] at s <;>exact s

theorem present {n : Nat} (u : 0<mass n S j) :
    ∃ i, i<n ∧ S i=j := by
  by_cases e : ∃ i, i<n ∧ S i=j
  · exact e
  have v : mass n S j=0 := by
    unfold mass;rw [←PaidTerminal.allZero n]
    apply PaidTerminal.ext
    intro i hi
    exact if_neg (fun y => e ⟨i,hi,y⟩)
  omega

theorem cannot_mix (g : Door m C l) (h : k≤2*m+1)
    (p : Surplus m k l (C m).pos (C m).rem 1) (u : Exceptional g K) : False := by
  have w := Cut.schedule g.window.enter
  have a := u.after
  have z := second g.last.valid l (x:=1) (by omega) (by have v:=g.pos;omega)
  have d := a.outer
  rw [show (1:Int)-1=0 by omega,show (1:Int)+1=2 by omega,g.clocks.2.2.1,g.clocks.2.2.2,d] at z
  obtain ⟨i,v,b⟩ := present (n:=2*m+1) (S:=g.X) (j:=site m l 1) (by omega)
  have high := hole g.last u.bound a v (by rw [show (2:Int)-1=1 by omega];exact b)
  have low := u.seed.1
  have le : rank (2*m+1) k l≤rank (2*m+1) K l := by
    by_cases y : rank (2*m+1) K l≤rank (2*m+1) k l
    · have t := hole w h p (out_bound g.central l)
        (by rw [show (1:Int)-1=0 by omega];exact (picked g.central l).2.1)
      exact (t (nest y low)).elim
    omega
  apply high
  rcases came g.opened v b with x|⟨_,x⟩|⟨_,x⟩
  · rcases came g.central v x with y|⟨_,y⟩|⟨y,_⟩
    · exact nest le (all_low w h p (Int.le_refl _) (saturation w h p).2.2.2 v y)
    · omega
    rw [y];exact low
  · omega
  · omega

#print axioms cannot_mix
#print axioms frozen_start
end PaidConflict
