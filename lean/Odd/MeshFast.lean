import Odd.MeshPack

/-! Test an entire square of excess pairs at once. The geometric grid
and the graph argument are unchanged. Arithmetic uses 24-bit lanes. -/
namespace E612.Odd.Mesh.Fast
open E612.Words
variable {p : Params}

def size (p : Params) := p.cap*p.cap
def C (p : Params) (a : ℕ) := ones (size p)*a
def X (p : Params) := across p.cap (· + 1)
def Y (p : Params) := down p.cap (· + 1)
def packed (p : Params) (f : ℕ → ℕ → ℕ) :=
  assemble 1 (fun k => f (k%p.cap+1) (k/p.cap+1)) (size p)

def threshold (p : Params) (b z : ℕ) :=
  min 262143 (max (2*p.n*b / (3*p.t))
    ((2*p.n*b*3*p.rank+p.h*p.n*z) / (3*p.t*3*p.rank+3*p.h)))

def capPair (p : Params) (u w : ℕ) :=
  if u = p.cap then 262143 else threshold p (u*w) (w+u)

def take (p : Params) (j l : ℕ) :=
  let d := Y p * src p j l + X p * j + packed p min * (l%2)
  ge (size p) (C p (p.cap-1)) (Y p) &&&
  ge (size p) (down p.cap (fun a => threshold p (a+1) 1)) (C p j) &&&
  ge (size p) (packed p (capPair p)) d

def headWord (T : Data p) (j l : ℕ) :=
  across p.cap (fun i => T.source j l (i+1))
def tailWord (T : Data p) (j f : ℕ) :=
  down p.cap (fun i => T.g j f (i+1))

def test (p : Params) (mask a z d : ℕ) :=
  Nat.beq (C p H &&& mask &&& ge (size p) (a+C p (p.t*d)) (z+Y p*d+C p 1)) 0

def cell (T : Data p) (j l : ℕ) : Bool :=
  let active := take p j l
  let a := headWord T j l
  let d := T.rise j l
  let left := active &&& ge (size p) (C p (p.t-1)) (Y p)
  let right := active &&& ge (size p) (Y p) (C p (p.t+1))
  let step := fun (mask f b : ℕ) =>
    let z := tailWord T j f
    test p mask a z d && test p mask a z (T.rise j b) && test p mask a z (T.rise j f)
  test p active a (tailWord T j l) d &&
  (if 1 ≤ l then step left (l-1) l else true) &&
  (if 2 ≤ l then step left (l-2) (l-1) else true) &&
  (if l+1 < width p j then step right (l+1) l else true) &&
  (if l+2 < width p j then step right (l+2) (l+1) else true)

def row (T : Data p) (j : ℕ) : Bool :=
  loop (fun i => Nat.beq (T.v i j) (T.v j (2*p.n-i-j)) &&
    Nat.ble (p.low+T.v i j) (p.den+T.v i (j+1))) p.n &&
  loop (fun l => cell T j l) (width p j)

def Checked (T : Data p) := ∀ j < p.n, row T j = true
def Fits (p : Params) : Prop :=
  p.n ≤ 1024 ∧ 0 < p.t ∧ p.t ≤ 12 ∧ 0 < p.cap ∧ p.cap ≤ 60 ∧ p.den ≤ 4096
instance (p : Params) : Decidable (Fits p) := by unfold Fits; infer_instance

end E612.Odd.Mesh.Fast
