import Lean

namespace PaidGap
def mx (a b : Int) : Int := if a ≤ b then b else a
def mx3 (a b c : Int) : Int := mx (mx a b) c

theorem intoLeft (a b : Int) : a ≤ mx a b := by
  unfold mx
  split <;> omega

theorem intoRight (a b : Int) : b ≤ mx a b := by
  unfold mx
  split <;> omega

theorem upper {a b c : Int} (ha : a ≤ c) (hb : b ≤ c) : mx a b ≤ c := by
  unfold mx
  split <;> omega

theorem first (a b c : Int) : a ≤ mx3 a b c :=
  Int.le_trans (intoLeft a b) (intoLeft (mx a b) c)

theorem second (a b c : Int) : b ≤ mx3 a b c :=
  Int.le_trans (intoRight a b) (intoLeft (mx a b) c)

theorem third (a b c : Int) : c ≤ mx3 a b c :=
  intoRight (mx a b) c

theorem limit3 {a b c z : Int} (ha : a ≤ z) (hb : b ≤ z) (hc : c ≤ z) :
    mx3 a b c ≤ z := upper (upper ha hb) hc

theorem upperShift {a b c z d : Int}
    (ha : a - d ≤ z) (hb : b - d ≤ z) (hc : c - d ≤ z) :
    mx3 a b c - d ≤ z := by
  have h := limit3 (z := z + d) (show a ≤ z+d by omega)
               (show b ≤ z+d by omega) (show c ≤ z+d by omega)
  omega

theorem sweep (x y p s l r d mp ms mt : Int)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hpaid : l+r ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hp : p ≤ mx3 (x-1+2*d) (y+1) (1+d+mp))
    (hs : s ≤ mx3 (x+2*l) (y-2+2*r) (1+l+r+ms))
    (hMark1 : d+mp ≤ 1+l+r+mt)
    (hMark2 : ms ≤ mt) :
    mx (p-1) s ≤ mx3 (x+2*(l+r)) y (1+l+r+mt) := by
  let z := mx3 (x+2*(l+r)) y (1+l+r+mt)
  have hx : x+2*(l+r) ≤ z := first _ _ _
  have hy : y ≤ z := second _ _ _
  have hz : 1+l+r+mt ≤ z := third _ _ _
  have hp' := upperShift (d := 1) (z := z)
      (show x-1+2*d-1 ≤ z by omega) (show y+1-1 ≤ z by omega)
      (show 1+d+mp-1 ≤ z by omega)
  have hs' := limit3 (z := z)
      (show x+2*l ≤ z by omega) (show y-2+2*r ≤ z by omega)
      (show 1+l+r+ms ≤ z by omega)
  exact upper (show p-1 ≤ z by omega) (show s ≤ z by omega)

theorem leftMeetingBounds (x y u v l r du dv mu mv me : Int)
    (hl : l ≤ 1) (hr : r ≤ 1) (hdv : dv ≤ 1)
    (hmv : mv ≤ 1) (hme : 0 ≤ me)
    (hu : u ≤ mx3 (x-1+2*l) (y+1) (1+du+mu))
    (hv : v ≤ mx3 (x+2) (y-2+2*r) (1+dv+mv))
    (hmark : du+mu ≤ 1+me) :
    mx (u-1) (v-2) ≤ mx3 x y (1+me) := by
  let z := mx3 x y (1+me)
  have hx : x ≤ z := first _ _ _
  have hy : y ≤ z := second _ _ _
  have hz : 1+me ≤ z := third _ _ _
  have hu' := upperShift (d := 1) (z := z)
    (show x-1+2*l-1 ≤ z by omega) (show y+1-1 ≤ z by omega)
    (show 1+du+mu-1 ≤ z by omega)
  have hv' := upperShift (d := 2) (z := z)
    (show x+2-2 ≤ z by omega) (show y-2+2*r-2 ≤ z by omega)
    (show 1+dv+mv-2 ≤ z by omega)
  exact upper (show u-1 ≤ z by omega) (show v-2 ≤ z by omega)

theorem retainedMinBounds (x y u v l r du dv mu mv me : Int)
    (hl : l ≤ 1) (hr : r ≤ 1) (hdu : du ≤ 1) (hmu : mu ≤ 1) (hme : 0 ≤ me)
    (hu : u ≤ mx3 (x-1+2*l) (y+1) (1+du+mu))
    (hv : v ≤ mx3 (x+2) (y-2+2*r) (1+dv+mv))
    (hmark : dv+mv ≤ 1+me) :
    mx (u-1) v ≤ mx3 (x+2) y (2+me) := by
  let z := mx3 (x+2) y (2+me)
  have hx : x+2 ≤ z := first _ _ _
  have hy : y ≤ z := second _ _ _
  have hz : 2+me ≤ z := third _ _ _
  have hu' := upperShift (d := 1) (z := z)
    (show x-1+2*l-1 ≤ z by omega) (show y+1-1 ≤ z by omega)
    (show 1+du+mu-1 ≤ z by omega)
  have hv' := limit3 (z := z)
    (show x+2 ≤ z by omega) (show y-2+2*r ≤ z by omega)
    (show 1+dv+mv ≤ z by omega)
  exact upper (show u-1 ≤ z by omega) (show v ≤ z by omega)


def sweepMark (paid prev base inherited : Int) : Int :=
  if paid = 0 ∧ prev = 1 then mx base inherited else base

theorem sweepMarkBounds (paid prev base inherited : Int)
    (hpaid : paid = 0 ∨ paid = 1) (hprev : prev = 0 ∨ prev = 1)
    (hb : 0 ≤ base) (hi : inherited ≤ 1) :
    let m := sweepMark paid prev base inherited
    base ≤ m ∧ prev+inherited ≤ 1+paid+m := by
  rcases hpaid with hp | hp <;> rcases hprev with hq | hq
  · simp [sweepMark, hp, hq]; omega
  · have hb' := intoLeft base inherited
    have hi' := intoRight base inherited
    simp [sweepMark, hp, hq]; omega
  · simp [sweepMark, hp, hq]; omega
  · simp [sweepMark, hp, hq]; omega

def meetingMark (charge source : Int) : Int :=
  if charge = 1 then source else 0

theorem meetingMarkBounds (charge source : Int)
    (hc : charge = 0 ∨ charge = 1) (hs : 0 ≤ source) (ht : source ≤ 1) :
    let m := meetingMark charge source
    0 ≤ m ∧ charge+source ≤ 1+m := by
  rcases hc with h | h
  · simp [meetingMark,h]; omega
  · simp [meetingMark,h]; omega

#print axioms sweepMarkBounds
#print axioms meetingMarkBounds
#print axioms sweep
#print axioms leftMeetingBounds
#print axioms retainedMinBounds
end PaidGap
