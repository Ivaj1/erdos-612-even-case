import Odd.Grid

/-! Finite checker for a grid of 37 units on each side. One word per
vertex and one per labelled triangle, all in unsigned 16-bit fields. -/
namespace E612.Odd.Grid

structure Mesh where
  vertices : ℕ
  labels : ℕ

def below (b : ℤ) (f : ℤ → Bool) :=
  let rec go : ℕ → Bool
    | 0 => true
    | i+1 => f i && go i
  go b.toNat

theorem get {b i : ℤ} {f : ℤ → Bool} (h : below b f = true)
    (lo : 0 ≤ i) (hi : i < b) : f i = true := by
  unfold below at h
  suffices ∀ n, below.go f n = true → i < (n:ℤ) → f i = true from
    this b.toNat h (by omega)
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below.go,Bool.and_eq_true]
    rintro ⟨he,hr⟩ hi
    by_cases h : i = n
    · rwa [h]
    exact ih hr (by omega)

def read (n i : ℕ) : ℤ := ((n >>> (16*i)) % 65536 : ℕ)

def Mesh.P (T : Mesh) (i j : ℤ) := read T.vertices ((i%37).toNat*37+(j%37).toNat)

def Mesh.g (T : Mesh) (i l u : ℤ) :=
  if 8 ≤ u then (0:ℤ) else
  min 15240 (read T.labels ((i.toNat*74+l.toNat)*8+(u-1).toNat))

def ix (j l : ℤ) := 36-j-l/2-l%2

/-- Necessary conditions for an edge of the excess graph. The first
alternative in each test is the homogeneous limit, the other is the
endpoint at r = 16. -/
def feasible (j l u w : ℤ) : Prop :=
  let d := ix j l*w+j*u+l%2*min u w
  (9*j ≤ 74*w ∨ (9*j-74*w)*48 ≤ 10*(37-3*j)) ∧
    (u = 8 ∨ 9*d ≤ 74*u*w ∨ (9*d-74*u*w)*48 ≤ 10*(37*(w+u)-3*d))

instance (j l u w : ℤ) : Decidable (feasible j l u w) := by unfold feasible; infer_instance

def dir (w : ℤ) := if 3 < w then 1 else if w < 3 then -1 else (0:ℤ)

def Mesh.edge (T : Mesh) (j l w u : ℤ) : Bool :=
  if feasible j l u w then
    below 3 fun a =>
      let last := l + dir w*a
      if 0 ≤ last ∧ last < 73-2*j then
        below (a+1) fun b =>
          decide (T.g (ix j l) (2*j+l%2) u - T.g j last w ≤
            (w-3)*(4096+slope T.P j (l+dir w*b)))
      else true
  else true

def Mesh.row (T : Mesh) (j : ℤ) : Bool :=
  (below 37 fun i => decide (T.P i j = T.P j (37-i-j) ∧ 3048 ≤ 4096+T.P i (j+1)-T.P i j)) &&
  below (73-2*j) fun l =>
    below 7 fun w => below 8 fun u => T.edge j l (w+1) (u+1)

def Mesh.Checked (T : Mesh) := ∀ j : ℕ, j < 37 → T.row j = true

theorem startRows {T : Mesh} : ∀ j : ℕ, j < 0 → T.row j = true := by omega
theorem nextRow {T : Mesh} {n : ℕ} (h : ∀ j : ℕ, j < n → T.row j = true)
    (e : T.row n = true) : ∀ j : ℕ, j < n+1 → T.row j = true :=
  Nat.forall_lt_succ_right.mpr ⟨h,e⟩

end E612.Odd.Grid
