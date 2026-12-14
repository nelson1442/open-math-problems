import Lean

namespace PaidGapTransfers
-- Adding one distinct label to a prefix changes its disagreement
-- with [1,k] by -1 if the added label is <= k, and +1 otherwise.
def delta (selected : Bool) : Int := if selected then -1 else 1

theorem forcedPair (u v : Int) (l r : Bool)
    (hr : r = true → l = true) (hv : v = u + delta l + delta r) :
    u + delta l = max u v - 1 := by
  cases l <;> cases r <;> simp [delta] at * <;> omega

theorem extremalTriple (u v : Int) (l m r : Bool)
    (hm : m = true → l = true) (hr : r = true → m = true)
    (hv : v = u + delta l + delta m + delta r) :
    u + delta l = max (u-1) (v-2) ∧
    v - delta r = max (v-1) (u-2) := by
  cases l <;> cases m <;> cases r <;> simp [delta] at * <;> omega

theorem retainMin (u v : Int) (l m r : Bool)
    (hm : m = true → l = true) (hr : r = true → m = true)
    (hv : v = u + delta l + delta m + delta r) :
    u + delta m ≤ max (u-1) v ∧
    v - delta r = max (v-1) (u-2) := by
  cases l <;> cases m <;> cases r <;> simp [delta] at * <;> omega

theorem retainMax (u v : Int) (l m r : Bool)
    (hm : m = true → l = true) (hr : r = true → m = true)
    (hv : v = u + delta l + delta m + delta r) :
    u + delta l = max (u-1) (v-2) ∧
    v - delta m ≤ max (v-1) u := by
  cases l <;> cases m <;> cases r <;> simp [delta] at * <;> omega

#print axioms forcedPair
#print axioms extremalTriple
#print axioms retainMin
#print axioms retainMax
end PaidGapTransfers
