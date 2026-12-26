import Lean
/-! Read untrusted words and build closed functions returning natural-number literals.
The indexing tree is only an accelerator. No property of the loader is assumed. -/
namespace E612.Odd.Weave
abbrev Book := Nat → Nat
def joinAt (n : Nat) (l r : Book) (i : Nat) := cond (Nat.ble n i) (r i) (l i)
def constant (x : Nat) (_ : Nat) := x
structure Data where
  entries : Book
  reserves : Book
  rows : Book
  cuts : Book
  hints : Book

open Lean Elab
private partial def bytes (d : ByteArray) (start n : Nat) : Nat :=
  if n ≤ 64 then Id.run do
    let mut x := 0
    for j in [:n] do x := (x <<< 8) + d[start+n-1-j]!.toNat
    return x
  else
    let k := n / 2
    bytes d start k + (bytes d (start+k) (n-k) <<< (8*k))
private partial def tree (a : Array Nat) (start n : Nat) : Expr :=
  if n ≤ 1 then mkApp (mkConst ``constant) (mkRawNatLit a[start]!)
  else let k := n/2
       mkApp3 (mkConst ``joinAt) (mkRawNatLit (start+k)) (tree a start k) (tree a (start+k) (n-k))
private def book (a : Array Nat) := tree a 0 a.size

elab "weaveData% " file:str : term => do
  let d ← IO.FS.readBinFile file.getString
  let n := bytes d 0 4
  let m := bytes d 4 4
  let mut entries := #[]
  for i in [:((n+63)/64)] do
    entries := entries.push (bytes d (8+214*64*i) (214*min 64 (n-64*i)))
  let mut loc := 8+214*n
  let mut reserves := #[]
  for _ in [:m] do
    reserves := reserves.push (bytes d loc 105)
    loc := loc+105
  let mut rows := #[]
  let mut cuts := #[]
  for j in [:2848] do
    let len := 3*(5695-2*j)
    rows := rows.push (bytes d loc len)
    loc := loc+len
    let amt := 2*(2+bytes d loc 2)
    cuts := cuts.push (bytes d loc amt)
    loc := loc+amt
  let mut hints := #[]
  for i in [:60] do
    let len := 11*(178-3*i)
    hints := hints.push (bytes d loc len)
    loc := loc+len
  unless loc = d.size do throwError "weave data length mismatch"
  return mkAppN (mkConst ``Data.mk) #[book entries,book reserves,book rows,book cuts,book hints]
end E612.Odd.Weave
