import Odd.MeshFast

/-! Local inequalities with one unit of reserve on every nonzero displacement.
The transitions in this checker keep the cell fixed. The proof of the graph
bound must account separately for crossing cell boundaries. -/
namespace E612.Odd.Mesh.Still
open E612.Words Fast
variable {p : Params}

def bonus (p : Params) (w : ℕ) := if w = p.t then 1 else 0

def cell (T : Data p) (j l : ℕ) : Bool :=
  let d := T.rise j l
  let a := headWord T j l + C p (p.t*d)
  let z := tailWord T j l + Y p*d + down p.cap (fun k => bonus p (k+1))
  Nat.beq (C p H &&& take p j l &&& ge (size p) a z) 0

def row (T : Data p) (j : ℕ) : Bool :=
  loop (fun i => Nat.beq (T.v i j) (T.v j (2*p.n-i-j)) &&
    Nat.ble (p.low+T.v i j) (p.den+T.v i (j+1))) p.n &&
  loop (fun l => cell T j l) (width p j)

def Checked (T : Data p) := ∀ j < p.n, row T j = true

end E612.Odd.Mesh.Still
