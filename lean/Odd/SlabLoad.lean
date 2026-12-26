import Lean
import Odd.SlabCheck

/-! This elaborator only constructs natural literals. Its output is checked in
the importing modules, including both coordinates and the activity mask. -/
namespace E612.Odd.Cross.Strip.Slab
open Lean Elab

private def number (f : Nat → Nat) (start n : Nat) : Nat :=
  if n ≤ 32 then Id.run do
    let mut a := 0
    for j in [:n] do a := (a <<< 24) + f (start + (n-1-j))
    return a
  else
    let m := n / 2
    number f start m + (number f (start+m) (n-m) <<< (24*m))
termination_by n
decreasing_by all_goals omega

elab "slabInput% " upper:num path:str : term => do
  let n := upper.getNat*14
  let a ← IO.FS.readBinFile path.getString
  if a.size != n*n*3 then throwError "Unexpected slab input length"
  let col := number id 0 n
  let rows := ((1 <<< (24*(n*n))) - 1) / ((1 <<< (24*n)) - 1)
  let xs := col * rows
  let ys := (E612.Words.stairs (n*n) - xs) / n
  let v := number (fun i =>
    a[3*i]!.toNat + 256*a[3*i+1]!.toNat + 65536*a[3*i+2]!.toNat) 0 (n*n)
  return mkApp3 (mkConst ``Board.mk) (mkRawNatLit xs) (mkRawNatLit ys) (mkRawNatLit v)
end E612.Odd.Cross.Strip.Slab
