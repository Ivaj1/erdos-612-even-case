import Odd.SlabBroad
import Odd.CreditLoad

/-! A compressed witness for the twelve-bit C11 verifier. The axes and
every recovered row are checked exactly as for an uncompressed witness.
Four consecutive widths can share a single kernel reduction. -/
namespace E612.Odd.Table.Broad
open Lean Elab CreditLoad Words

def Rows (T : Table) (i l h : ℕ) : Prop :=
  ∀ w, l≤w → w<h → row12 T 8 255 i (w+1)=true

theorem gather {T : Table} {i l h : ℕ}
    (e : (List.range (h-l)).all (fun n => row12 T 8 255 i (l+n+1)) = true) :
    Rows T i l h := by
  intro w lo hi
  have t := List.all_eq_true.mp e (w-l) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le lo] at t

theorem joinRows {T : Table} {i l m h : ℕ} (x : Rows T i l m) (y : Rows T i m h) :
    Rows T i l h := by
  intro w lo hi
  by_cases e : w < m
  · exact x w lo e
  exact y w (by omega) hi

def paste (x y k : ℕ) := x+(y <<< k)

def repeatRow (x n : ℕ) (k : ℕ) : ℕ :=
  if k≤1 then x else
    let m := k/2
    let a := repeatRow x n m
    let b := paste a a (24*n*m)
    if k=2*m then b else paste b x (48*n*m)
termination_by k
decreasing_by omega

def sparseCoords (r i : ℕ) :=
  let n := r+1
  let x := repeatRow (stairs n) n n
  let y := (stairs (n*n)-x)/n
  let h := ones (n*n)*r
  if i=0 then x+h else if i=1 then y+h else 2*h-(x+y)

/-- Store a nonzero run with a bit offset. Zero rows have no run. -/
private def rowTree (v : Array (ℕ × ℕ)) (l h : Nat) : ℕ × Expr :=
  if h≤l+1 then (v[l]!.1,mkRawNatLit v[l]!.2) else
    let m := (l+h)/2
    let (a,x) := rowTree v l m
    let (b,y) := rowTree v m h
    (a,mkApp3 (mkConst ``paste) x y (mkRawNatLit (b-a)))
termination_by h-l
decreasing_by all_goals omega

private def wedge (r : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : Expr := Id.run do
  let mut terms := #[]
  for y in [:r+1] do
    let mut row := 0
    let mut part := 0
    for i in [:r+1-y] do
      let x := r-y-i
      part := (part <<< 24)+f x y i
      if i%64=63 || x=0 then
        row := (row <<< (24*(i%64+1))) + part
        part := 0
    if row != 0 then
      let l := Nat.log2 (row ^^^ (row-1))
      terms := terms.push (24*(r+1)*y+l,row >>> l)
  if terms.isEmpty then return mkRawNatLit 0
  let (offset,tree) := rowTree terms 0 terms.size
  return mkApp3 (mkConst ``paste) (mkRawNatLit 0) tree (mkRawNatLit offset)

private def args (v : Array Expr) : Expr :=
  let ty := mkConst ``Nat
  v.foldr (fun x l => mkApp3 (mkConst ``List.cons [.zero]) ty x l)
    (mkApp (mkConst ``List.nil [.zero]) ty)

elab "sparseInput% " rank:num t:num cap:num path:str : term => do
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
  let hs := #[wedge r (fun x y _ => h x y),wedge r (fun _ y z => h y z),wedge r (fun x _ z => h z x)]
  let mut costs := #[]
  for u in [:U] do
    costs := costs.push (wedge r (fun x y z => g x y u+256*g y z u+65536*g z x u))
  return mkAppN (mkConst ``Table.mk)
    #[mkRawNatLit d, mkRawNatLit (2*rank.getNat), mkRawNatLit t.getNat, mkRawNatLit U,
      mkApp (mkConst ``sparseCoords) (mkRawNatLit r), mkApp (mkConst ``CreditLoad.surf) (args hs),
      mkApp (mkConst ``CreditLoad.readRows) (args costs)]
end E612.Odd.Table.Broad
