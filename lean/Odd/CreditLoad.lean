/- The axis and literal packers follow Odd.DilateLoad. -/
import Lean
import Odd.Check

/-!
The elaborator is a data loader only. Its output is a Table made of natural
number literals and list lookups. A bug in the loader cannot prove Checked.
-/
namespace E612.Odd
namespace CreditLoad
open Lean Elab

def lookup (xs : List Nat) (i : Nat) := xs.getD i 0
def surf (xs : List Nat) (i _ : Nat) := lookup xs i
def readRows (xs : List Nat) (i u : Nat) := lookup xs (u-1) >>> (8*i)

private def lits (xs : Array Nat) : Expr :=
  let ty := mkConst ``Nat
  xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [.zero]) ty (mkRawNatLit x) l)
    (mkApp (mkConst ``List.nil [.zero]) ty)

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


/-- The C11 input is a witness, never an oracle. Each assembled array
is checked by kernel reduction in the importing module. -/
elab "creditCertificate% " rank:num t:num cap:num path:str : term => do
  let d := t.getNat * (3*rank.getNat-1)
  let period := d+t.getNat
  let U := cap.getNat
  let r := d+U
  let n := r+1
  let a ← IO.FS.readBinFile path.getString
  let mut base := 0
  while base < a.size && a[base]! != 10 do base := base+1
  base := base+1
  let start := base+4*period*period
  unless a.size == start + n*(n+1)/2*U do throwError "incorrect C11 dimensions"
  let h := fun x y =>
    let j := base+4*((x%period)*period+y%period)
    a[j]!.toNat+256*a[j+1]!.toNat+65536*a[j+2]!.toNat+16777216*a[j+3]!.toNat
  let g := fun x y u => a[start+(x*n-x*(x-1)/2+y)*U+u]!.toNat
  let mut xyz := #[]
  let mut hints := #[]
  let mut costs := #[]
  for i in [:3] do
    xyz := xyz.push (axis r i id)
    hints := hints.push (number (fun j =>
      let x := j%n
      let y := j/n
      let z := r-(x+y)
      if r < x+y then 0 else if i=0 then h x y else if i=1 then h y z else h z x) 0 (n*n))
  for u in [:U] do
    costs := costs.push (number (fun j =>
      let x := j%n
      let y := j/n
      let z := r-(x+y)
      if r < x+y then 0 else g x y u+256*g y z u+65536*g z x u) 0 (n*n))
  return mkAppN (mkConst ``Table.mk)
    #[mkRawNatLit d, mkRawNatLit (2*rank.getNat), mkRawNatLit t.getNat, mkRawNatLit U,
      mkApp (mkConst ``lookup) (lits xyz), mkApp (mkConst ``surf) (lits hints),
      mkApp (mkConst ``readRows) (lits costs)]

end CreditLoad
end E612.Odd
