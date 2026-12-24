import Odd.MeshParallel

/-! Reuse a sliding window of five consecutive target words. -/
namespace E612.Odd.Mesh.Fast.Slide
open E612.Words
variable {p : Params}
def one (T : Data p) (j l zl2 zl1 z0 zr1 zr2 : ℕ) : Bool :=
  let active := take p j l
  let a := headWord T j l
  let d := T.rise j l
  let left := active &&& ge (size p) (C p (p.t-1)) (Y p)
  let right := active &&& ge (size p) (Y p) (C p (p.t+1))
  let step := fun (mask f b z : ℕ) =>
    test p mask a z d && test p mask a z (T.rise j b) && test p mask a z (T.rise j f)
  test p active a z0 d &&
  (if 1 ≤ l then step left (l-1) l zl1 else true) &&
  (if 2 ≤ l then step left (l-2) (l-1) zl2 else true) &&
  (if l+1 < width p j then step right (l+1) l zr1 else true) &&
  (if l+2 < width p j then step right (l+2) (l+1) zr2 else true)
def window (T : Data p) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => true
  | l+1,zl1,z0,zr1,zr2 =>
      let z := tailWord T j (l-2)
      one T j l z zl1 z0 zr1 zr2 && window T j l z zl1 z0 zr1
def run (T : Data p) (j k : ℕ) :=
  window T j k (tailWord T j (k-2)) (tailWord T j (k-1)) (tailWord T j k) (tailWord T j (k+1))

theorem run_eq (T : Data p) (j k : ℕ) :
    run T j k = loop (cell T j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loop,← ih]
    unfold run
    rw [window,show k+1-2 = k-1 by omega,show k+1-1 = k by omega]
    rfl

def row (T : Data p) (j : ℕ) : Bool :=
  loop (fun i => Nat.beq (T.v i j) (T.v j (2*p.n-i-j)) &&
    Nat.ble (p.low+T.v i j) (p.den+T.v i (j+1))) p.n &&
  run T j (width p j)

theorem row_eq (T : Data p) (j : ℕ) : row T j = Fast.row T j := by
  rw [row,run_eq]
  rfl

def Checked (T : Data p) := ∀ j < p.n, row T j = true

theorem claim {T : Data p} {r : ℕ} (h : Checked T) (hp : p.Ready)
    (small : Fits p) (hr : p.rank ≤ r) : Claim r (p.t*(3*r-1)) := by
  apply Fast.claim (T:=T) _ hp small hr
  intro j hj
  rw [← row_eq]
  exact h j hj

end E612.Odd.Mesh.Fast.Slide
