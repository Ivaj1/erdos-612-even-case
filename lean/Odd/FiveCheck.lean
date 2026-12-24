import Odd.GridCheck

/-! For each source triangle the labels decrease in the incoming excess.
The stored cutoff is certified by excluding the immediately preceding
excess. The proof in FiveSound handles all smaller values at once. -/
namespace E612.Odd.Five
open Grid

structure Data where
  vertices : ℕ → ℕ
  labels : ℕ → ℕ
  cuts : ℕ → ℕ

def Data.P (T : Data) (i j : ℤ) := read (T.vertices (i%91).toNat) (j%91).toNat

def Data.g (T : Data) (i l u : ℤ) :=
  if 21 ≤ u then (0:ℤ) else
  min 10320 (read (T.labels i.toNat) (l.toNat*21+(u-1).toNat))

def Data.cut (T : Data) (j l w : ℤ) := read (T.cuts j.toNat) (l.toNat*21+(w-1).toNat)

def ix (j l : ℤ) := 90-j-l/2-l%2

def outer (j w : ℤ) : Prop := 15*j ≤ 182*w ∨ (15*j-182*w)*1521 ≤ 43*(91-3*j)
instance (j w : ℤ) : Decidable (outer j w) := by unfold outer; infer_instance

def pair (j l u w : ℤ) : Prop :=
  let d := ix j l*w+j*u+l%2*min u w
  u = 21 ∨ 15*d ≤ 182*u*w ∨ (15*d-182*u*w)*1521 ≤ 43*(91*(w+u)-3*d)
instance (j l u w : ℤ) : Decidable (pair j l u w) := by unfold pair; infer_instance

def feasible (j l u w : ℤ) := outer j w ∧ pair j l u w
def dir (w : ℤ) := if 5 < w then 1 else if w < 5 then -1 else (0:ℤ)

def Data.src (T : Data) (j l u : ℤ) := T.g (ix j l) (2*j+l%2) u

def Data.edge (T : Data) (j l w : ℤ) : Bool :=
  if outer j w then
    let u := T.cut j l w
    let a₀ := T.src j l u
    decide (u = 1 ∨ (1 < u ∧ u ≤ 21 ∧ 1 ≤ ix j l ∧ ¬pair j l (u-1) w)) &&
    below 3 fun a =>
      let last := l + dir w*a
      if 0 ≤ last ∧ last < 181-2*j then
        below (a+1) fun b =>
          decide (a₀ - T.g j last w ≤ (w-5)*(1024+slope T.P j (l+dir w*b)))
      else true
  else true

def Data.row (T : Data) (j : ℤ) : Bool :=
  (below 91 fun i => decide (T.P i j = T.P j (91-i-j) ∧ 645 ≤ 1024+T.P i (j+1)-T.P i j)) &&
  below (181-2*j) fun l =>
    (below 20 fun u => decide (T.src j l (u+2) ≤ T.src j l (u+1))) &&
    below 20 fun w => T.edge j l (w+1)

def Data.Checked (T : Data) := ∀ j : ℕ, j < 91 → T.row j = true

theorem startRows {T : Data} : ∀ j : ℕ, j < 0 → T.row j = true := by omega
theorem nextRow {T : Data} {n : ℕ} (h : ∀ j : ℕ, j < n → T.row j = true)
    (e : T.row n = true) : ∀ j : ℕ, j < n+1 → T.row j = true :=
  Nat.forall_lt_succ_right.mpr ⟨h,e⟩

end E612.Odd.Five
