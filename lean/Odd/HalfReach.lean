import Odd.MeshWindow

/-! For long positive steps it is enough to bound the entire incoming
label by the slope floor along the segment. This test uses five adjacent
triangles and does not require the step to stay inside the chart. -/
namespace E612.Odd.Mesh.Half
open Grid
variable {p : Params} {T : Data p} {d : ℕ}

def clear (T : Data p) (d j l : ℕ) : Bool :=
  let b := T.block (src p j l) (2*j+l%2)
  let g := T.rise j
  let s := d * min (min (g l) (g (l+1))) (min (g (l+2)) (min (g (l+3)) (g (l+4))))
  loop (fun u => Nat.ble (entry b (u+1)) s) p.cap

def clearRow (T : Data p) (d j : ℕ) : Bool := loop (clear T d j) (width p j)

def Clear (T : Data p) (d : ℕ) := ∀ j < p.n, clearRow T d j = true

theorem along (cert : Clear T d) (grid : T.GridOK) (hp : p.Regular)
    {j l b u : ℤ} (hj : 0 ≤ j) (hj' : j < p.n) (hl : 0 ≤ l)
    (hl' : l < 2*(p.n:ℤ)-1-2*j) (hu : 1 ≤ u) (hu' : u ≤ p.cap)
    (lo : l ≤ b) (hi : b ≤ l+4) :
    T.G (ix p j l) (2*j+l%2) u ≤ (d:ℤ)*(p.den+slope T.P j b) := by
  have le := atIndex (cert j.toNat (by omega)) (show l.toNat < width p j.toNat by
    unfold width; omega)
  unfold clear at le
  have z := atIndex le (show u.toNat-1 < p.cap by omega)
  rw [Nat.ble_eq,Nat.sub_add_cancel (by omega : 1 ≤ u.toNat)] at z
  have g : T.source j.toNat l.toNat u.toNat ≤ d * T.rise j.toNat b.toNat := by
    apply le_trans (min_le_right _ _)
    apply z.trans
    apply Nat.mul_le_mul_left
    have e : b.toNat=l.toNat ∨ b.toNat=l.toNat+1 ∨ b.toNat=l.toNat+2 ∨
      b.toNat=l.toNat+3 ∨ b.toNat=l.toNat+4 := by omega
    rcases e with h|h|h|h|h <;> rw [h] <;> omega
  have c := Int.ofNat_le.mpr g
  rw [Int.natCast_mul,grid.rise_eq hp,Int.toNat_of_nonneg hj,Int.toNat_of_nonneg (by omega : 0 ≤ b)] at c
  unfold Data.G ix
  rw [show ((p.n:ℤ)-1-j-l/2-l%2).toNat = src p j.toNat l.toNat by unfold src;omega,
    show (2*j+l%2).toNat = 2*j.toNat+l.toNat%2 by omega]
  exact c

end E612.Odd.Mesh.Half
