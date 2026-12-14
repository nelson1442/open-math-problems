import PaidFront
namespace PaidIncoming
open PaidArm PaidEnvelope PaidTilt PaidPhysical PaidMass PaidClock PaidSwitch PaidGeometry
  PaidCurve PaidCapacity PaidPlateau PaidProfile PaidFlux PaidBirth PaidChain PaidRays PaidSlice
  PaidFront
open scoped Classical

variable {m k a b : Nat} {S T : Conf} {l : Bool} {x t j p r : Int} {Q R : Clock}
  {es : List Event} {e : Event}

theorem away (u : Legal (2*m+1) j S T a b) (k : Nat)
    (g : j≠site m l (x-1)) (w : j≠site m l x) :
    ray m k l T x=ray m k l S x := by
  let a' := along m l j
  have eq : site m l a'=j := site_inv m l j
  have y : a'≠x-1 := by intro z; rw [z] at eq; exact g eq.symm
  have b' : a'≠x := by intro z; rw [z] at eq; exact w eq.symm
  have w' := flux (m:=m) (l:=l) (t:=a') (a:=a) (b:=b) (S:=S) (T:=T)
    (by rw [eq]; exact u) k x
  simpa [bit,y,b'] using w'

theorem stalled (u : Band m ((m:Int)-p) S Q T R)
    (w : R (site m l p)=m-p) (k : Nat) (a : 0≤p) :
    ray m k l T (p+1)=ray m k l S (p+1) := by
  induction u with
  | nil => rfl
  | @cons S Q X T R x y i u d h tail ih =>
    have z := tail.smaller (site m l p)
    have a1 : i≠site m l (p+1-1) := by
      rw [show p+1-1=p by omega]
      intro g; subst i
      unfold drop at z; omega
    have a2 : i≠site m l (p+1) := by
      intro g; subst i
      rw [site_shape _ _ (by omega)] at h; omega
    exact (ih w).trans (away u k a1 a2)

theorem bound (q : Schedule m S Q es) (u : Legal (2*m+1) e.site S T e.low e.high)
    (ad : Admits m Q es e) (b : Before e es) (eq : e.site=site m l p)
    (h : k≤2*m+1) (v : Eligible m k l p) (a : 0≤p) (z : p<m)
    (d : Q (site m l p)=m-p) (f : Q (site m l (p+1))=m-p)
    (g : ray m k l S (p+1)≤D m k l-p) :
    ray m k l T (p+1)≤D m k l-p := by
  have w : e.tick=2*((m:Int)-p) := by
    have y : width m e.site=(m:Int)-p := by rw [eq,site_shape m l a]
    have y' : Q e.site=(m:Int)-p := by rw [eq]; exact d
    rcases ad with ⟨_,t⟩|⟨_,_⟩ <;> omega
  obtain ⟨V,R,fs,old,gt,slice⟩ := extract (t:=2*((m:Int)-p)) q
    (fun e' t => by have := b e' t; omega)
  have x := stalled slice.band d k a
  have entry := PaidFront.init old h v a z (fun _ => notPast old gt)
    (by rw [← x]; exact g)
  have final := PaidFront.band (slice.snoc q u ad b w).band old.valid entry
  apply final p (by omega) (by omega)
  · left; rw [eq]; unfold drop; omega
  · intro j g h
    rw [show j=p+1 by omega,eq]
    have ne : site m l (p+1)≠site m l p := by
      cases l <;> simp [site] <;> omega
    unfold drop; omega

#print axioms away
#print axioms stalled
#print axioms bound
end PaidIncoming
