import Odd.GridCheck

/-! A second triangular grid, with the maximum incoming label stored
as an extra field. Checking its upper bound once per incoming label
avoids repeating that part of the work for every possible endpoint. -/
namespace E612.Odd.Four
open Grid

structure Data where
  vertices : ℕ
  labels : ℕ → ℕ
  peaks : ℕ → ℕ

def Data.P (T : Data) (i j : ℤ) := read T.vertices ((i%61).toNat*61+(j%61).toNat)

def Data.g (T : Data) (i l u : ℤ) :=
  if 13 ≤ u then (0:ℤ) else
  min 5481 (read (T.labels i.toNat) (l.toNat*13+(u-1).toNat))

def Data.peak (T : Data) (j l w : ℤ) := read (T.peaks j.toNat) (l.toNat*13+(w-1).toNat)

def ix (j l : ℤ) := 60-j-l/2-l%2

def outer (j w : ℤ) : Prop := 12*j ≤ 122*w ∨ (12*j-122*w)*192 ≤ 22*(61-3*j)
instance (j w : ℤ) : Decidable (outer j w) := by unfold outer; infer_instance

def pair (j l u w : ℤ) : Prop :=
  let d := ix j l*w+j*u+l%2*min u w
  u = 13 ∨ 12*d ≤ 122*u*w ∨ (12*d-122*u*w)*192 ≤ 22*(61*(w+u)-3*d)
instance (j l u w : ℤ) : Decidable (pair j l u w) := by unfold pair; infer_instance

def feasible (j l u w : ℤ) := outer j w ∧ pair j l u w
def dir (w : ℤ) := if 4 < w then 1 else if w < 4 then -1 else (0:ℤ)

def Data.edge (T : Data) (j l w : ℤ) : Bool :=
  if outer j w then
    (below 13 fun u => if pair j l (u+1) w then
       decide (T.g (ix j l) (2*j+l%2) (u+1) ≤ T.peak j l w) else true) &&
    below 3 fun a =>
      let last := l + dir w*a
      if 0 ≤ last ∧ last < 121-2*j then
        below (a+1) fun b =>
          decide (T.peak j l w - T.g j last w ≤ (w-4)*(1024+slope T.P j (l+dir w*b)))
      else true
  else true

def Data.row (T : Data) (j : ℤ) : Bool :=
  (below 61 fun i => decide (T.P i j = T.P j (61-i-j) ∧ 609 ≤ 1024+T.P i (j+1)-T.P i j)) &&
  below (121-2*j) fun l =>
    below 12 fun w => T.edge j l (w+1)

def Data.Checked (T : Data) := ∀ j : ℕ, j < 61 → T.row j = true

theorem startRows {T : Data} : ∀ j : ℕ, j < 0 → T.row j = true := by omega
theorem nextRow {T : Data} {n : ℕ} (h : ∀ j : ℕ, j < n → T.row j = true)
    (e : T.row n = true) : ∀ j : ℕ, j < n+1 → T.row j = true :=
  Nat.forall_lt_succ_right.mpr ⟨h,e⟩

end E612.Odd.Four
