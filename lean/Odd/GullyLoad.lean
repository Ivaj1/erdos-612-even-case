import Lean
import Odd.GullyCode
/-! Emit a balanced term of compressed reverse differences. The graph
theorem never assumes the correctness of the extractor or of the search. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open Lean Elab
def choose (xs : List Nat) (i : Nat) := xs.getD i 0

def glue (l r shift : Nat) := l+(r <<< (24*shift))
def fill (n v : Nat) := onesAt n 131072 + (v <<< 24)

private def assemble (lines : Array Expr) (width lo hi : Nat) : Expr :=
  if hi ≤ lo+1 then lines[lo]! else
    let mid := (hi+lo)/2
    mkApp3 (mkConst ``glue) (assemble lines width lo mid)
      (assemble lines width mid hi) (mkRawNatLit (width*(mid-lo)))
termination_by hi-lo
decreasing_by all_goals omega

private def digits (f : Nat → Nat) (s n : Nat) : Nat :=
  if n ≤ 32 then Id.run do
    let mut a := 0
    for j in [:n] do a := (a <<< 24) + f (s+(n-1-j))
    return a
  else
    let m := n/2
    digits f s m + (digits f (s+m) (n-m) <<< (24*m))
termination_by n
decreasing_by all_goals omega

elab "gullyInput% " a:num b:num path:str : term => do
  let data ← IO.FS.readBinFile path.getString
  let wide := 255<85*a.getNat/100+43*a.getNat/100
  let mut pos := 0
  let line := fun i p => mkRawNatLit (unpack a.getNat i p)
  let mut lines := #[line 0 0]
  for _ in [1:14*b.getNat] do
    let n := data[pos]!.toNat + 256*data[pos+1]!.toNat
    let start := pos+2
    let m := if wide then (n+1)/2 else (n+2)/3
    let coeff := fun i =>
      if n ≤ i then 0 else
      if wide then
        data[start+2*(n-1-i)]!.toNat + 256*data[start+2*(n-1-i)+1]!.toNat
      else data[start+n-1-i]!.toNat
    let payload := digits (fun i => if wide then coeff i+4096*coeff (i+m)
       else coeff i+256*coeff (i+m)+65536*coeff (i+m+m)) 0 m
    lines := lines.push (line n payload)
    pos := start+n*(if wide then 2 else 1)
  unless data.size = pos do throwError "Unexpected length of the row stream"
  let w := 14*b.getNat
  let mut pages := #[]
  for i in [:(w+rows-1)/rows] do
    let v := assemble lines w (i*rows) (min w ((i+1)*rows))
    pages := pages.push (mkApp2 (mkConst ``fill) (mkRawNatLit (w*rows)) v)
  let ty := mkConst ``Nat
  let ls := pages.foldr (fun x l => mkApp3 (mkConst ``List.cons [.zero]) ty x l)
    (mkApp (mkConst ``List.nil [.zero]) ty)
  return mkApp (mkConst ``Stream.mk) (mkApp (mkConst ``choose) ls)
end E612.Odd.Cross.Strip.Slab.Gully
