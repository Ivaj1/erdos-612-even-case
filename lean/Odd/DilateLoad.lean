/- Adapted from Layer/Load.lean for (ii), with h up to 42 and halved input costs. -/
import Lean
import Odd.Check

/-!
The elaborator is a data loader only. Its output is a Table made of natural
number literals and list lookups. A bug in the loader cannot prove Checked.
-/
namespace E612.Odd
namespace DilateLoad
open Lean Elab

def lookup (xs : List Nat) (i : Nat) := xs.getD i 0
def readRows (U : Nat) (xs : List Nat) (i u : Nat) := lookup xs (i*U + (u-1))

private def lits (xs : Array Nat) : Expr :=
  let ty := mkConst ``Nat
  xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [.zero]) ty (mkRawNatLit x) l)
    (mkApp (mkConst ``List.nil [.zero]) ty)

private def expand (s : String) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let data := s.toUTF8
  let dec := fun (x : UInt8) => x - (if x > 92 then 49 else 48)
  for i in [:data.size/2] do
    let x := dec data[2*i]!
    let len := (dec data[2*i+1]!).toNat + 1
    for _ in [:len] do out := out.push (2*x)
  return out

/-- Balanced concatenation keeps the cost of constructing the literals low. -/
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

private def axis (r i : Nat) (f : Nat → Nat) : Nat :=
  let n := r + 1
  let rows := ((1 <<< (24*(n*n))) - 1) / ((1 <<< (24*n)) - 1)
  if i = 0 then number (fun x => f (r+x)) 0 n * rows
  else if i = 1 then
    (let block := Words.ones n
     let rec loop (y : Nat) (acc : Nat) : Nat :=
       match y with
       | 0 => acc
       | z+1 => loop z ((acc <<< (24*n)) + block * f (r+z))
     loop n 0)
  else
    let seq := number (fun x => f (2*r-x)) 0 (2*r+1)
    let mask := (1 <<< (24*n)) - 1
    let rec diag (y : Nat) (acc : Nat) : Nat :=
      match y with
      | 0 => acc
      | z+1 => diag z ((acc <<< (24*n)) + ((seq >>> (24*z)) &&& mask))
    diag n 0

elab "dilateCertificate% " d:num k:num h:num cap:num data:str : term => do
  let r := d.getNat + cap.getNat
  let n := r + 1
  let rows := ((data.getString.splitOn "\n").filter (· != "")).toArray.map expand
  unless rows.size = 2*cap.getNat && rows.all (·.size == n*n) do
    throwError "incorrect certificate dimensions"
  let mut xyz := #[]
  let mut hints := #[]
  let mut costs := #[]
  for i in [:3] do
    xyz := xyz.push (axis r i id)
    for u in [1:cap.getNat+1] do
      let read := fun (a : ByteArray) => (if i = 0 then number (fun j => a[j]!.toNat) 0 (n*n)
        else number (fun j =>
          let x := j%n
          let y := j/n
          let z := r-(x+y)
          a[if i = 1 then y+n*z else z+n*x]!.toNat) 0 (n*n))
      hints := hints.push (read rows[cap.getNat+u-1]!)
      costs := costs.push (read rows[u-1]!)
  let rowsFn := mkApp (mkConst ``readRows) (mkRawNatLit cap.getNat)
  return mkAppN (mkConst ``Table.mk)
    #[mkRawNatLit d.getNat, mkRawNatLit k.getNat, mkRawNatLit h.getNat, mkRawNatLit cap.getNat,
      mkApp (mkConst ``lookup) (lits xyz), mkApp rowsFn (lits hints), mkApp rowsFn (lits costs)]

end DilateLoad
end E612.Odd
