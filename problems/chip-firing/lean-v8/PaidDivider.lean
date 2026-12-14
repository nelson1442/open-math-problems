import PaidHub
namespace PaidDivider
open PaidHub PaidPole PaidTwins PaidInterior PaidGlide PaidField PaidOpening PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}
variable {x₀ x₁ i₀ : Nat}

theorem erasure (q : Schedule m T Q es) (h : k≤2*m+1) (r : K≤2*m+1)
    (ea : rank (2*m+1) k l=2*D m k l) (ev : rank (2*m+1) K l=2*D m K l)
    (lt : D m k l<D m K l) (j : x<D m k l)
    (sat : roof (D m k l-1) x<P m k l T x) : P m K l T (D m K l-1)≤0 := by
  obtain ⟨u,f,s⟩ := establish q (PaidErase.scheme (D m k l) (D m K l))
    (by omega : rank (2*m+1) k l≤rank (2*m+1) K l)
    (PaidErase.start h r ea ev lt)
  have top : u≤D m k l := by
    by_cases z : D m k l<u
    · have y : f (D m k l-1)=0 := by
        have v := s.ready.strict (D m k l-1) (by omega)
        rw [up, PaidRoof.zero (d:=D m k l-1) (by omega)] at v
        have c := s.ready.major (D m k l-1)
        have n := nonneg m k l T (D m k l-1); omega
      let d := D m k l-1
      have ff : f (d+1)=0 := by
        have f1 := s.ready.roofed (d+1)
        rw [PaidRoof.zero (by unfold d; omega)] at f1
        have g := s.ready.major (d+1)
        have n := nonneg m k l T (d+1); omega
      have g : ∀ t, t≤d → f t≤roof d t := by
        intro t a
        let B (i : Int) := f i≤roof d i ∧ f i-roof d i≤f (i+1)-roof d (i+1)
        have z := step_right (P:=B) a (by
          unfold B; rw [ff, PaidRoof.zero (d:=d) (t:=d) (by omega), PaidRoof.zero (by omega)]
          unfold d at *; omega) (by
          intro i l r b
          have x := bend d i; rw [if_pos r] at x
          have a := s.ready.sparse i
          unfold B at *; rw [show i-1+1=i by omega]
          unfold curl at *; omega)
        exact z.1
      have c := g x (by unfold d; omega)
      have n := s.ready.major x
      unfold d at *; omega
    omega
  have fence := s.holds top (D m K l-1)
  unfold between PaidErase.erase at fence
  rw [PaidRoof.zero (by omega),show max (u-(D m K l-1)) 0=0 by omega] at fence
  have v := s.ready.major (D m K l-1)
  omega

theorem advance (w : Reach m K l 0 S Q T R) (k : Nat) :
    ray m k l S 1-debt m l Q 1≤ray m k l T 1-debt m l R 1 := by
  induction w with
  | root => exact Int.le_refl _
  | next _ _ u _ _ _ ih =>
    rw [flux u,drop_debt];unfold bit;omega

theorem near (q : Schedule m S Q es) (h : k≤2*m+1) (x : 1≤D m k l)
    (a : debt m l Q 0=0) (g : D m k l-1+debt m l Q 1≤ray m k l S 1) :
    roof (D m k l-1) 0 ≤ P m k l S 0 := by
  have s := slope_H m k l S Q x
  rw [show (1:Int)-1=0 by omega] at s
  have t : 0≤H m k l S Q (D m k l) := by
    have positive := outward_debt q.valid l (by omega) (by omega : 0≤D m k l) (by omega)
    have nz := nonneg m k l S (D m k l)
    unfold H; rw [tri_base _ (by omega)]; omega
  have v := rise x (fun _ _ _ => concave q.valid l h (by omega) (by omega))
    (by rw [show (1:Int)-1=0 by omega];omega) t
  have c := up (D m k l) 0
  unfold H roof at *;omega

theorem shield (q : Schedule m S Q es) (h : k≤2*m+1) (r : K≤2*m+1)
    (ea : rank (2*m+1) k l=2*D m k l) (ev : rank (2*m+1) K l=2*D m K l)
    (lt : D m k l<D m K l) (j : 1≤D m k l)
    (a : debt m l Q 0=0) (g : D m k l-1+debt m l Q 1≤ray m k l S 1)
    (z : D m k l+1≤ray m k l S 0) : Dry m K l S 0 := by
  apply Classical.byContradiction;intro bad
  obtain ⟨T,R,_,w,p,s⟩ := witness q r bad
  obtain ⟨y,v⟩ := fixed w (Int.le_refl _) k
  have i := advance w k
  have n := near p h j (by omega) (by omega)
  have x := PaidEnvelope.slope m k l T 0
  have m1 := roof_up (D m k l-1) 0
  have t := erasure p h r ea ev lt (show 0-1<D m k l by omega) (by omega)
  omega

#print axioms erasure
#print axioms shield
end PaidDivider
