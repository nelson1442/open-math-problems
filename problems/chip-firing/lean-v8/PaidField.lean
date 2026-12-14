import PaidOpening
namespace PaidField
open PaidOpening PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}
variable {x₀ x₁ i₀ : Nat}

structure Field (m k K : Nat) (l : Bool) (d b h : Int) : Prop where
  pos : 1≤h
  right : h<d
  left : h<b
  low : k≤2*m+1
  high : K≤2*m+1
  rk : rank (2*m+1) k l=2*(d-h)+1
  rK : rank (2*m+1) K l=2*d
  rj : rank (2*m+1) k (!l)=2*b
  rJ : rank (2*m+1) K (!l)=2*(b-h)+1

def Game (m k K : Nat) (l : Bool) (d b h : Int) (S : Conf) :=
  Play d b h (P m k l S) (P m K (!l) S) (PaidDyad.between m k K l S) (PaidDyad.between m K k (!l) S)

theorem Field.swap (p : Field m k K l d b h) : Field m K k (!l) b d h :=
  ⟨p.pos,p.left,p.right,p.high,p.low,p.rJ,p.rj,by simpa using p.rK,by simpa using p.rk⟩

theorem Field.le (p : Field m k K l d b h) : rank (2*m+1) k l≤rank (2*m+1) K l := by
  rw [p.rk,p.rK];have := p.pos;omega

theorem Game.swap (p : Game m k K l d b h S) : Game m K k (!l) b d h S := by
  unfold Game;rw [Bool.not_not];exact PaidDuet.Play.swap p

theorem head_cap (p : Field m k K l d b h) (u : Schedule m S Q es) (t : Int) :
    P m k l S t≤roof (d-h) t := by
  have x := bounded u l p.low t
  have cf := (diamond (rank_ok _ _ l p.low).1 t).1
  rw [p.rk] at x cf;rw [show (2*(d-h)+1)/2=d-h by omega] at cf;omega

theorem pure (p : Field m k K l d b h) :
    PaidDyad.between m k K l (center m)=PaidOpening.start (2*h-1) := by
  funext t;unfold PaidDyad.between PaidOpening.start
  rw [init_pot _ _ _ p.low,init_pot _ _ _ p.high,p.rk,p.rK,←Int.sub_mul,
    show 2*d-(2*(d-h)+1)=2*h-1 by omega]

theorem open_game (p : Field m k K l d b h) : Game m k K l d b h (center m) := by
  have a : P m k l (center m)=PaidOpening.start (2*(d-h)+1) := by
    funext t;rw [init_pot _ _ _ p.low,p.rk];rfl
  have b1 : P m K (!l) (center m)=PaidOpening.start (2*(b-h)+1) := by
    funext t;rw [init_pot _ _ _ p.high,p.rJ];rfl
  unfold Game;rw [a,b1,pure p,pure p.swap]
  exact begin_play p.pos p.right p.left

theorem outside (l : Bool) (x y k : Nat) :
    Low (!l) k (outer (!l) x y) ↔ ¬Low l k (inner l x y) := by
  cases l <;>simp [outer,inner,Low]

theorem inside (l : Bool) (x y k : Nat) :
    Low (!l) k (inner (!l) x y) ↔ ¬Low l k (outer l x y) := by
  cases l <;>simp [outer,inner,Low]

theorem reverse (u : Legal (2*m+1) (site m l y) S T x₀ x₁) :
    Legal (2*m+1) (site m (!l) (-y)) S T x₀ x₁ := by
  rw [PaidRays.flip];exact u

theorem strike (u : Legal (2*m+1) (site m l y) S T x₀ x₁)
    (a : Low l k (outer l x₀ x₁)) :
    2≤curl (P m k l S) y ∧ (∀ t, P m k l T t=P m k l S t+if y=t then 1 else 0) := by
  have i := inner_low u a
  constructor
  · unfold curl;rw [folded]
    exact crowd_pair (p:=Low l k) u l i a
  intro t;rw [delta u];simp [i,a];omega

theorem back (u : Legal (2*m+1) (site m l y) S T x₀ x₁)
    (a : Low l k (inner l x₀ x₁)) (b : ¬Low l k (outer l x₀ x₁)) :
    1≤curl (P m k l S) y ∧ P m k l T=lower (P m k l S) y := by
  constructor
  · unfold curl;rw [folded]
    exact crowd_one (p:=Low l k) (in_bound u l) a (picked u l).1
  funext t;rw [delta u];simp [a,b,lower]

theorem none (u : Legal (2*m+1) (site m l y) S T x₀ x₁)
    (a : ¬Low l k (inner l x₀ x₁)) : P m k l T=P m k l S := by
  have z : ¬Low l k (outer l x₀ x₁) := fun v => a (inner_low u v)
  funext t;rw [delta u];simp [a,z]

theorem isolate (u : Legal (2*m+1) (site m l y) S T x₀ x₁)
    (p : Field m k K l d b h) (a : Low l k (outer l x₀ x₁))
    (f : Game m k K l d b h S) (s : Schedule m T Q es) : Game m k K l d b h T := by
  have v := nest p.le a
  have r := reverse u
  have x := none (k:=k) r (by rw [inside];exact fun h => h a)
  have z := none (k:=K) r (by rw [inside];exact fun h => h v)
  have c := strike u a
  have d := strike u v
  have e : PaidDyad.between m k K l T=PaidDyad.between m k K l S := by
    funext t;unfold PaidDyad.between;rw [c.2,d.2];omega
  have o : PaidDyad.between m K k (!l) T=PaidDyad.between m K k (!l) S := by
    funext t;unfold PaidDyad.between;rw [x,z]
  unfold Game at f ⊢;rw [e,o,z]
  exact f.self c.1 c.2 (nonneg _ _ _ _) (convex_prefix _ _ _ _) (head_cap p s)

#print axioms open_game
#print axioms isolate
end PaidField
