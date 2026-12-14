import PaidInterior
namespace PaidTwins
open PaidInterior PaidGlide PaidField PaidOpening PaidDuet PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}
variable {x₀ x₁ i₀ : Nat}

structure Even (m k : Nat) (l : Bool) (C : Track) : Prop where
  size : k≤2*m+1
  parity : rank (2*m+1) k l=2*D m k l
  pos : 1≤D m k l
  lock : Hit m k l (C ((m:Int)-1)).pos (C ((m:Int)-1)).rem 1 ∨
    (D m k l<m ∧ ¬Dry m k l (C ((m:Int)-1)).pos 1)

theorem from_even (u : Chain m C) (a : occurs m C e) (z : ¬isC m C e)
    (v : Record m C e k) : Even m k e.left C := by
  have h := from_record u a z v
  have s := h.pos
  have j := h.wide
  refine ⟨v.1,h.even,by omega,?_⟩
  by_cases t : e.r<m
  · right
    have p := PaidEdge.middle u a v z (Or.inl t)
    refine ⟨p.2.2,fun bad => avoid u a z v p ?_ (r:=(m:Int)-1) (by omega) (by omega)⟩
    unfold Safe;rw [show (m:Int)-(m-1)=1 by omega];exact bad
  left
  have y := a.2.2
  have r := a.2.1
  have post : e.post=true := by split at y <;> first | assumption | omega
  unfold snap ht at h
  rw [if_pos post,show e.r=m by omega,show (m:Int)-m+1=1 by omega] at h
  exact h

theorem Even.wet (h : Even m k l C) (p : Chain m C) : ¬Dry m k l (C ((m:Int)-1)).pos 0 := by
  intro z
  rcases h.lock with t|t
  · have w := D_bounds m k l h.size
    have b := h.pos
    have n := t.wet (p.cut (by omega) (by omega)).schedule
    have a := z _ (by omega : 0≤(1:Int)-1)
    omega
  · exact t.2 (z.weaker (by omega))

theorem unchanged (w : Reach m K l 0 S Q T R) (k : Nat) (t : Int) (z : 0≤t) :
    P m k (!l) T t=P m k (!l) S t := by
  induction w with
  | root => rfl
  | next _ _ v h _ _ ih =>
    rw [delta (reverse v),if_neg (by omega),if_neg (by omega)]
    omega

theorem jointly (q : Schedule m S Q es) (v : k≤2*m+1) (w : K≤2*m+1)
    (x : 1≤D m K l) (z : ¬Dry m K l S 0) (y : ¬Dry m k (!l) S 0) :
    ∃ T R fs, Schedule m T R fs ∧ 0<P m K l T (D m K l-1) ∧ 0<P m k (!l) T (D m k (!l)-1) := by
  obtain ⟨A,_,_,r,u,a⟩ := witness q w z
  have n : ¬Dry m k (!l) A 0 := by
    intro bad;apply y;intro t f
    rw [←unchanged r _ t f];exact bad t f
  obtain ⟨T,R,fs,g,h,b⟩ := witness u v n
  have e := unchanged g K (D m K l-1) (by omega)
  rw [Bool.not_not] at e
  exact ⟨T,R,fs,h,by omega,b⟩

theorem inner (u : Chain m C) (p : Even m K l C) (v : Even m k (!l) C)
    (i : D m K l<m) (j : D m k (!l)<m) (t : m<D m K l+D m k (!l)) : False := by
  have hm := p.pos
  obtain ⟨_,_,_,r,a,b⟩ := jointly (u.cut (r:=(m:Int)-1) (by omega) (by omega)).schedule
    v.size p.size p.pos (p.wet u) (v.wet u)
  exact PaidInterior.overlap r v.size p.size p.parity v.parity i j t a b

#print axioms from_even
#print axioms jointly
#print axioms inner
end PaidTwins
