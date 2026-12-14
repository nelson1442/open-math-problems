import PaidSlice
namespace PaidMoves
open PaidTerminal PaidPhysical PaidMass PaidClock PaidSwitch PaidPass

variable {n x y : Nat} {i j a b : Int} {S X Y Z T : Conf}

theorem point (h : 0 < mass n S j) : ∃ z, z<n ∧ S z=j := by
  apply Classical.byContradiction
  intro f
  have u : mass n S j ≤ 0 := by
    unfold mass
    apply sum_nonpos
    intro i hi
    have w : S i≠j := fun e => f ⟨i,hi,e⟩
    simp [atSite,w]
  omega

theorem two (xy : x<y) (yn : y<n) (l : S x=j) (r : S y=j) : 2≤mass n S j :=
  has_pair (T:=fun z => if z=x then j-1 else if z=y then j+1 else S z)
    ⟨xy,yn,l,r,by intros; rfl⟩

theorem single (h : mass n S j=1) :
    ∃ z, z<n ∧ S z=j ∧ ∀ w, w<n → S w=j → w=z := by
  obtain ⟨z,zn,zj⟩ := point (show 0<mass n S j by omega)
  refine ⟨z,zn,zj,?_⟩
  intro w wn wj
  by_cases u : w<z
  · have q := two u zn wj zj; omega
  by_cases v : z<w
  · have q := two v wn zj wj; omega
  omega

theorem zeroEmpty (w : mass n S j=0) : PaidPhysical.Empty n S j := by
  intro z h t
  have u : total n (spike z 1) ≤ mass n S j := by
    apply sum_mono
    intro y _
    by_cases p : y=z
    · subst y; simp [spike,atSite,t]
    · simp only [spike,atSite,p,if_false]; omega
  rw [one,if_pos h] at u
  omega

theorem isPair (u : Legal n i S T x y) (h : mass n S i=2) : Pair n i S T := by
  have w : mass n T i=0 := by rw [fired u]; unfold diff; omega
  refine ⟨x,y,u,?_⟩
  intro z hz zj
  by_cases t : z=x ∨ z=y
  · exact t
  exact (zeroEmpty w z hz (by rw [u.move z hz]; omega)).elim

theorem isTriple (u : Legal n i S T x y) (h : mass n S i=3) :
    ∃ s, Triple n i s S T := by
  have w : mass n T i=1 := by rw [fired u]; unfold diff; omega
  obtain ⟨z,zn,zj,only⟩ := single w
  have xy := u.lt
  have yn := u.bound
  rw [u.move z zn] at zj
  have zx : z≠x := by intro e; rw [if_pos e] at zj; omega
  rw [if_neg zx] at zj
  have zy : z≠y := by intro e; rw [if_pos e] at zj; omega
  rw [if_neg zy] at zj
  have rest : ∀ q, q<n → S q=i → q=x ∨ q=y ∨ q=z := by
    intro q qn qi
    by_cases a : q=x
    · exact Or.inl a
    by_cases b : q=y
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (only q qn (by rw [u.move q qn,if_neg a,if_neg b,qi])))
  by_cases lo : z<x
  · refine ⟨-1,z,x,y,lo,xy,yn,zj,u.l,u.r,?_,by simpa using u⟩
    intro q qn qi; have t := rest q qn qi; omega
  by_cases hi : y<z
  · exact ⟨1,x,y,z,xy,hi,zn,u.l,u.r,zj,rest,by simpa using u⟩
  · refine ⟨0,x,z,y,by omega,by omega,yn,u.l,zj,u.r,?_,by simpa using u⟩
    intro q qn qi; have t := rest q qn qi; omega

theorem isolated (u : Legal n i S T x y) (d : far i j) (z : Nat) (h : z<n) :
    T z=j ↔ S z=j := by
  rw [u.move z h]
  unfold far at d
  by_cases a : z=x
  · subst z; rw [u.l]; omega
  by_cases b : z=y
  · subst z; rw [u.r]; omega
  rw [if_neg a,if_neg b]

theorem pair_swap (u : Pair n i S X) (v : Pair n j X T) (d : far i j) :
    ∃ Y, Pair n j S Y ∧ Pair n i Y T := by
  obtain ⟨a,b,p,r⟩ := u
  obtain ⟨c,e,q,t⟩ := v
  obtain ⟨Y,g,k⟩ := switch p q d
  exact ⟨Y,⟨c,e,g,fun z h u => t z h ((isolated p d z h).mpr u)⟩,
            ⟨a,b,k,fun z h u => r z h ((isolated g (far_sym d) z h).mp u)⟩⟩

theorem exchange (u : Pair n j S X) (p : LR n a i X T) (lt : i<j) :
    ∃ Y, LR n a i S Y ∧ Pair n j Y T := by
  induction p with
  | start => exact ⟨_,.start,u⟩
  | @next k W T q v ih =>
    obtain ⟨Z,r,s⟩ := ih (by omega)
    change Pair n k W T at v
    obtain ⟨V,t,w⟩ := pair_swap s v (by unfold far; omega)
    exact ⟨_,.next r t,w⟩

theorem prepend {r : Bool} (u : Pair n (site r a) S X)
    (p : Pass n r (a+1) X i T) : Pass n r a S i T := by
  generalize eq : a+1=b at p
  induction p with
  | start => rw [← eq]; exact .next .start u
  | next _ v ih => exact .next ih v

theorem prependL (u : Pair n a S X) (p : LR n (a+1) i X T) : LR n a i S T :=
  prepend (r:=false) u p

theorem prependR (u : Pair n (b-1) S X) (p : RL n (b-1) i X T) : RL n b i S T := by
  unfold RL at *
  rw [show -(b-1)= -b+1 by omega] at p
  apply prepend _ p
  simpa [site] using u

#print axioms isPair
#print axioms isTriple
#print axioms exchange
#print axioms prependL
#print axioms prependR
end PaidMoves
