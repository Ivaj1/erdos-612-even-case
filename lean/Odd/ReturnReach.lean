import Odd.MeshWindow

/-! For a move longer than one cell keep the receiving label.
Every slope between the two endpoints must suffice. -/
namespace E612.Odd.Mesh.Return
open Grid
variable {p : Params} {T : Data p} {d : ℕ}

def floorRise (T : Data p) (j l : ℕ) : ℕ → ℕ
  | 0 => T.rise j l
  | k+1 => min (floorRise T j l k) (T.rise j (l+(k+1)))

theorem floor_le (T : Data p) (j l : ℕ) {k b : ℕ} (h : b ≤ k) :
    floorRise T j l k ≤ T.rise j (l+b) := by
  induction k with
  | zero => simp [show b=0 by omega,floorRise]
  | succ k ih =>
    unfold floorRise
    by_cases e : b = k+1
    · rw [e]; exact min_le_right _ _
    exact (min_le_left _ _).trans (ih (by omega))

def test (T : Data p) (d j l : ℕ) : Bool :=
  let b := T.block (src p j l) (2*j+l%2)
  let peak := entry b 1
  loop (fun u => Nat.ble (entry b (u+1)) peak) p.cap &&
  (Nat.ble peak (d*floorRise T j l 4) ||
   loop (fun k =>
     if l+k < width p j then
       let S := floorRise T j l k
       let a := T.block j (l+k)
       loop (fun i => Nat.ble peak (min p.budget (entry a (p.t+d+i))+(d+i)*S))
         (p.cap-(p.t+d))
     else true) 5)

def testRow (T : Data p) (d j : ℕ) : Bool := loop (test T d j) (width p j)
def Long (T : Data p) (d : ℕ) := ∀ j < p.n, testRow T d j = true

set_option maxHeartbeats 1200000 in
theorem along (cert : Long T d) (grid : T.GridOK) (hp : p.Regular)
    {j l b u f : ℤ} {w : ℕ} (hw : p.t+d ≤ w) (hw' : w < p.cap)
    (hj : 0 ≤ j) (hj' : j < p.n) (hl : 0 ≤ l)
    (hl' : l < 2*(p.n:ℤ)-1-2*j) (hu : 1 ≤ u) (hu' : u ≤ p.cap)
    (lo : l ≤ b) (hi : b ≤ f) (hf : f ≤ l+4) (hf' : f < 2*(p.n:ℤ)-1-2*j) :
    T.G (ix p j l) (2*j+l%2) u - T.G j f w ≤ ((w:ℤ)-p.t)*(p.den+slope T.P j b) := by
  have le := atIndex (cert j.toNat (by omega)) (show l.toNat < width p j.toNat by
    unfold width; omega)
  unfold test at le
  rw [Bool.and_eq_true,Bool.or_eq_true] at le
  have z := atIndex le.1 (show u.toNat-1 < p.cap by omega)
  rw [Nat.ble_eq,Nat.sub_add_cancel (by omega : 1 ≤ u.toNat)] at z
  have g : T.source j.toNat l.toNat u.toNat ≤
      T.g j.toNat f.toNat w + (w-p.t)*T.rise j.toNat b.toNat := by
    apply le_trans (min_le_right _ _) (le_trans z _)
    have inc {k : ℕ} (h : b.toNat-l.toNat ≤ k) :
        floorRise T j.toNat l.toNat k ≤ T.rise j.toNat b.toNat := by
      simpa only [Nat.add_sub_of_le (show l.toNat ≤ b.toNat by omega)] using
        floor_le T j.toNat l.toNat h
    rcases le.2 with a|a
    · rw [Nat.ble_eq] at a
      exact a.trans ((Nat.mul_le_mul (by omega) (inc (by omega))).trans (Nat.le_add_left _ _))
    · have q := atIndex a (show f.toNat-l.toNat < 5 by omega)
      rw [Nat.add_sub_of_le (show l.toNat ≤ f.toNat by omega),
        ite_eq_left (by unfold width; omega)] at q
      have r := atIndex q (show w-(p.t+d)<p.cap-(p.t+d) by omega)
      rw [Nat.ble_eq,Nat.add_sub_of_le hw, show d+(w-(p.t+d))=w-p.t by omega] at r
      exact r.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (inc (by omega))) _)
  have c := Int.ofNat_le.mpr g
  rw [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub (by omega : p.t ≤ w),grid.rise_eq hp,
    Int.toNat_of_nonneg hj,Int.toNat_of_nonneg (by omega : 0 ≤ b)] at c
  unfold Data.G ix
  rw [show ((p.n:ℤ)-1-j-l/2-l%2).toNat = src p j.toNat l.toNat by unfold src;omega,
    show (2*j+l%2).toNat = 2*j.toNat+l.toNat%2 by omega,Int.toNat_natCast]
  unfold Data.source at c
  omega

end E612.Odd.Mesh.Return
