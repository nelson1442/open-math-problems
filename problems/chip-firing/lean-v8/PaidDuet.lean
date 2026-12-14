import PaidBrace
namespace PaidDuet
open PaidBrace PaidCloak PaidWings PaidLatched PaidLevel PaidRibbon PaidSide PaidThreat PaidConflict PaidException PaidDoor PaidOrigin PaidBirthplace PaidSpark PaidCrown PaidOrdered PaidMix PaidLower PaidAbove PaidEdge PaidTransport PaidSlots PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidNormalize PaidChain PaidSlice
  PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidFill PaidDry PaidEven PaidSpan PaidRays
open PaidProfile (bit)
open scoped Classical

variable {m k K : Nat} {S T U : Conf} {l : Bool} {t x p j r : Int}
  {Q R J : Clock} {es fs : List Event} {C : Track} {c a b : Checkpoint} {e f : Point}
variable {d r' s y z b w h i j' : Int} {A B W V F G U' V' F' G' : Pot}
variable {V₀ W₀ X Y X' Y' A' B' : Pot}

structure Duet (d b h : Int) (A B X Y F G : Pot) : Prop where
  l1 : Wing d h A F
  l2 : Wing b h B G
  i1 : Inside A F d
  i2 : Inside B G b
  m1 : ∀ t, X t≤F t
  m2 : ∀ t, Y t≤G t
  slack : ∀ t, F t-X t=G (-t)-Y (-t)
  count : Match h F G
  state : Mirror d b h A B F G

def Play (d b h : Int) (A B X Y : Pot) := ∃ F G, Duet d b h A B X Y F G

theorem Duet.swap (v : Duet d b h A B X Y F G) : Duet b d h B A Y X G F :=
  ⟨v.l2,v.l1,v.i2,v.i1,v.m2,v.m1,by
    intro t;have a := v.slack (-t);rw [Int.neg_neg] at a;exact a.symm,v.count.swap,v.state.swap⟩

theorem Play.swap (v : Play d b h A B X Y) : Play b d h B A Y X := by
  obtain ⟨F,G,p⟩ := v
  exact ⟨G,F,p.swap⟩

theorem Play.deny (v : Play d b h A B X Y) (a : 0<X (d-1)) (z : 0<Y (b-1)) : False := by
  obtain ⟨F,G,p⟩ := v
  have e := p.m1 (d-1);have e' := p.m2 (b-1)
  have i : 1≤q G b := by unfold q;rw [p.l2.rib.flat b (by omega)];omega
  have t := excludes p.l1.rib (p.l1.nonneg _) (p.count.locked p.l2.rib p.l2.room i) (p.state.2.2.1 i)
  unfold q at t;rw [p.l1.rib.flat d (by omega)] at t;omega

theorem Play.same (v : Play d b h A B X Y)
    (p : ∀ F, Wing d h A F → Wing d h A' F) (r : ∀ G, Wing b h B G → Wing b h B' G)
    (i : ∀ F, Wing d h A F → Inside A F d → Inside A' F d)
    (j : ∀ G, Wing b h B G → Inside B G b → Inside B' G b)
    (x : ∀ F, Step A F A' F) (y : ∀ G, Step B G B' G) :
    Play d b h A' B' X Y := by
  obtain ⟨F,G,w⟩ := v
  have n := p F w.l1;have t := r G w.l2
  exact ⟨F,G,n,t,i F w.l1 w.i1,j G w.l2 w.i2,w.m1,w.m2,w.slack,w.count,
    w.state.next w.l1 w.l2 n t (x F) (y G) (Or.inl (Int.le_refl _)) w.count w.count⟩

theorem Play.self (v : Play d b h A B X Y) (g : 2≤curl A y)
    (a : ∀ t, A' t=A t+(if y=t then 1 else 0))
    (n : ∀ t, 0≤A' t) (c : Convex A') (e : ∀ t, A' t≤roof (d-h) t) :
    Play d b h A' B X Y := by
  apply v.same (fun _ x => ⟨x.room,x.rib,c,n,e⟩) (fun _ x => x) _ (fun _ _ x => x)
    (fun _ => .self g a) (fun _ => .quiet (fun _ => Int.le_refl _) (fun _ => Int.le_refl _))
  intro F p i t
  have z := i t
  rw [a]
  by_cases m : y=t
  · subst t;have l := i (y-1);have r := i (y+1);have x := bend d y; have b := (p.rib.stable y).1
    unfold curl at *;omega
  omega

theorem Play.split (v : Play d b h A B X Y) (a : ∀ t, A' t≤A t) (g : ∀ t, B' t≤B t)
    (n : ∀ t, 0≤A' t) (c : Convex A') (t : ∀ t, 0≤B' t) (w : Convex B') :
    Play d b h A' B' X Y := by
  apply v.same (fun _ x => ⟨x.room,x.rib,c,n,fun i => Int.le_trans (a i) (x.bounded i)⟩)
    (fun _ x => ⟨x.room,x.rib,w,t,fun i => Int.le_trans (g i) (x.bounded i)⟩)
    (fun _ _ q i => by have := q i;have := a i;omega)
    (fun _ _ q i => by have := q i;have := g i;omega)
    (fun _ => .quiet a (fun _ => Int.le_refl _)) (fun _ => .quiet g (fun _ => Int.le_refl _))

theorem Play.middle (v : Play d b h A B X Y) (g : 2≤curl X y)
    (a : ∀ t, X' t=X t+(if y=t then 1 else 0))
    (c : ∀ t, Y' t=Y t+(if -y=t then 1 else 0)) :
    Play d b h A B X' Y' := by
  obtain ⟨F,G,p⟩ := v
  have u := (p.l1.rib.stable y).2
  have e := separate p.m1 (show curl F y<curl X y by omega)
  have s : ∀ t, X' t≤F t := by
    intro t;rw [a];by_cases j : y=t
    · subst t;omega
    have := p.m1 t;omega
  have d1 : ∀ t, F t-X' t=G (-t)-Y' (-t) := by
    intro t;rw [a,c];have := p.slack t;omega
  have r : ∀ t, Y' t≤G t := by
    intro t;have z := d1 (-t);rw [Int.neg_neg] at z;have := s (-t);omega
  exact ⟨F,G,p.l1,p.l2,p.i1,p.i2,s,r,d1,p.count,p.state⟩

theorem Play.shift (v : Play d b h A B X Y) (g : 1≤curl A y) (c : 1≤curl Y (-y))
    (a : ∀ t, 0≤lower A y t) (cv : Convex (lower A y))
    (nn : ∀ t, 0≤Y t) (mv : Convex Y) :
    Play d b h (lower A y) B (lift X y) (lower Y (-y)) := by
  obtain ⟨F,G,p⟩ := v
  obtain ⟨z,hi,u,e,j,m2⟩ := choose_shift p.count.swap p.l1.rib p.l2.rib p.m2 mv nn c
  obtain ⟨r2,up⟩ := shifted p.count.swap p.l2.rib hi u e j
  rw [Int.neg_neg] at up
  have match0 := (shift_match p.count.swap z).swap
  have m := match0
  rw [←Int.neg_neg z] at r2
  have f := assemble p.l1 p.l2 p.i1 p.count p.state up g a cv
    (by rw [Int.neg_neg];exact match0) r2
  rw [Int.neg_neg] at f r2
  have w : ∀ t, lift F (-z) t-lift X y t=lower G z (-t)-lower Y (-y) (-t) := by
    intro t;unfold lift lower;have := p.slack t;omega
  have m1 : ∀ t, lift X y t≤lift F (-z) t := by
    intro t;have := w t;have := m2 (-t);omega
  have b1 : Inside B (lower G z) b := by intro t;have := p.i2 t;unfold lower;omega
  exact ⟨_,_,⟨p.l1.room,f.2.1,cv,a,by intro t;have := p.l1.bounded t;unfold lower;omega⟩,
    ⟨p.l2.room,r2,p.l2.cv,p.l2.nonneg,p.l2.bounded⟩,f.1,b1,m1,m2,w,m,f.2.2⟩

#print axioms Play.deny
#print axioms Play.same
#print axioms Play.self
#print axioms Play.split
#print axioms Play.middle
#print axioms Play.shift
end PaidDuet
