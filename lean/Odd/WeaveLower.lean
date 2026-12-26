import Odd.WeaveFlex

/-! Extra test for a change of height function. The comparison uses
the same owner as the two main checks. -/
namespace E612.Odd.Weave.Rated
open Adaptive

def lower (d : Data) (j : Nat) :=
  loop (fun i => Nat.ble 33423 (rise (cell d j (start d j (i+1)-1)))) (count d j)

def floors (d : Data) (a n : Nat) :=
  loop (fun i => lower d (a+i)) n

theorem high (d : Data) (a n : Nat) (ok : floors d a n = true) :
    Slice (lower d) a (a+n) :=
  atPart _ _ _ ok
end E612.Odd.Weave.Rated
