import PaidSingle
namespace PaidCharge
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidSwitch PaidGeometry PaidCurve
  PaidPlateau PaidFlux PaidRoof PaidShadow PaidDyad PaidConvex PaidFence
open scoped Classical

variable {m k K a b i n : Nat} {S T : Conf} {l : Bool}
  {t d j y r x v u z e : Int} {A B V W f g : Pot} {Q : Clock} {es : List Event}

def charge (d e : Int) : Fence :=
  fun u f t => roof (e+u) t-f t + roof d t-roof (u-1) t

theorem calc_charge (d e u : Int) (f : Pot) (t : Int) :
    curl (charge d e u f) t =
      (if t≤e+u then 1 else 0)-curl f t+(if t≤d then 1 else 0)-
      (if t≤u-1 then 1 else 0) := by
  have a := bend (e+u) t
  have b := bend d t
  have c := bend (u-1) t
  unfold curl charge at *
  omega

theorem high (p : Shadow A d u f) (v : u≤0) (a : 0≤e+u)
    (old : ∀ t, B t≤charge d e u f t) (nb : ∀ t, 0≤B t) (h : 1≤curl B y) :
    y≤e+u := by
  by_cases s : y≤e+u
  · exact s
  have zero : ∀ i, e+u≤i → B i=0 := by
    intro i h
    have z := old i
    have g := nb i
    unfold charge at z
    rw [PaidRoof.zero h,p.full i (by omega),PaidRoof.zero (d:=u-1) (by omega)] at z
    omega
  unfold curl at h
  rw [zero _ (by omega),zero _ (by omega),zero _ (by omega)] at h
  omega

theorem difference (d e u : Int) (f : Pot) (t : Int) :
    charge d e (pushed u u) (lower f u) t =
    charge d e u f t+max (e+u+1-t) 0-max (u-1-t) 0 := by
  have a := up (e+u+1) t
  have b := up u t
  rw [show e+u+1-1=e+u by omega] at a
  unfold charge pushed lower
  rw [if_pos rfl,show e+(u+1)=e+u+1 by omega,show u+1-1=u by omega]
  omega

theorem scheme (d e : Int) (a : d≤e) : Scheme d (-d) 0 (charge d e) := by
  constructor
  · intro A f u p convex lo hi t
    rw [calc_charge]
    by_cases b : u≤t ∧ t≤d
    · have := p.occ b.1 b.2; omega
    · have := convex t; omega
  · intro A B W f u y z p convex lo hi lu mv old cb nb ch t
    have previous := old t
    by_cases eq : z=u
    · subst z; rw [difference]; unfold pushed at hi
      rcases ch with c|⟨g,o⟩
      · rw [c]; omega
      · have w := high p (by omega) (by omega) old nb g
        rw [o]; omega
    · have r : y<u-1 := PaidErase.below p mv (by omega)
      have v : charge d e (pushed u z) (lower f z) t =
          charge d e u f t+(if t<z then 1 else 0) := by
        unfold charge pushed lower
        rw [if_neg eq]; omega
      rw [v]
      rcases ch with c|⟨g,o⟩
      · rw [c]; omega
      rw [o]
      by_cases h : z≤t ∧ t≤y
      · have c : ∀ i, t≤i → i≤y → curl (charge d e u f) i≤0 := by
          intro i l b
          have w := p.band
          rw [calc_charge,mv.run i (by omega) b]; omega
        have := strict_run old cb h.2 c g; omega
      · omega

theorem parity (d : Int) (a : 0≤d) (t : Int) :
    cap (2*d+1) t=roof d t-roof (-d-1) t := by
  by_cases z : -d-1≤t
  · rw [PaidRoof.zero z,Int.sub_zero]
    have h := (diamond (v:=2*d+1) (by omega) t).2.2 (by omega) (by omega)
    rwa [show (2*d+1)/2=d by omega] at h
  rw [negative _ (by omega),show (2*d+1)/2=d by omega,tri_base _ (by omega)]
  have p := step_right (P:=fun i => roof d i-roof (-d-1) i=0-(2*d+1)*i)
    (x:=t) (y:= -d-1) (by omega) (by
      have h := (diamond (v:=2*d+1) (by omega) (-d-1)).2.2 (by omega) (by omega)
      rw [negative _ (by omega),show (2*d+1)/2=d by omega,tri_base _ (by omega)] at h
      dsimp only; rw [PaidRoof.zero (d:= -d-1) (by omega)]; omega) (by
      intro i _ hi g
      rw [roof_up,roof_up,Int.mul_sub,Int.mul_one]; omega)
  exact p.symm

theorem start (h : k≤2*m+1) (h' : K≤2*m+1)
    (a : rank (2*m+1) k l=2*d+1) (b : rank (2*m+1) K l≤2*e+2)
    (w : d≤e) :
    PaidFence.State d (-d) 0 (charge d e) (P m k l (center m)) (between m k K l (center m))
      (-d) (cap (2*d+1)) := by
  have nn := (rank_ok (2*m+1) k l h).1
  have o := shadow_origin l h
  unfold D at o
  dsimp only at o
  rw [a,show (2*d+1)/2=d by omega,if_neg (by omega)] at o
  refine ⟨o,convex_start (by omega),by omega,?_⟩
  intro _ t
  unfold between charge
  rw [init_pot _ _ _ h',init_pot _ _ _ h,a,parity d (by omega)]
  by_cases pos : 0≤t
  · rw [show max (-t) 0=0 by omega,Int.mul_zero,Int.mul_zero]
    have g : 0≤roof (e+ -d) t := (tri_bound _).1
    omega
  · have v := (mirror (e+ -d) (by omega) (x:= -t) (by omega)).1
    rw [Int.neg_neg] at v
    have g : 0≤roof (e+ -d) (-t) := (tri_bound _).1
    have bound := Int.mul_le_mul_of_nonneg_right
      (show rank (2*m+1) K l-(2*d+1)≤2*(e+ -d)+1 by omega) (show 0≤ -t by omega)
    rw [Int.sub_mul] at bound
    rw [show max (-t) 0= -t by omega]
    omega

#print axioms scheme
#print axioms parity
#print axioms start
end PaidCharge
