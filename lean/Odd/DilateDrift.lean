import Odd.DilateProof

/-! Can one repair the projected test by adding a multiple of total
rounding error? Every true trajectory has bounded error even on one
residue class. The plain local interval loses this restriction. -/
namespace E612.Odd.Table.Drift
open Dilate Finset

def motion (t s : ℕ) (b : ℕ → ℕ) (i : ℕ) : ℤ :=
  (b i:ℤ)+b (i+1)+b (i+2)-3*(s:ℤ)*t

def err (t s r : ℕ) (a u : ℕ → ℕ) (i : ℕ) : ℤ :=
  (r:ℤ)*motion t s (proj r s a) i - s*((u (i+1):ℤ)-t)

variable {r s t : ℕ} {a u : ℕ → ℕ}

theorem exact_error (hr : 2 ≤ r) (s : ℕ)
    (eq : ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1)) (i : ℕ) :
    err t s r a u i = (remd r s a i:ℤ)-remd r s a (i+3) := by
  have q := eq i
  have h₀ := split_mass r s a i
  have h₁ := split_mass r s a (i+1)
  have h₂ := split_mass r s a (i+2)
  zify [show 1 ≤ 3*r by omega] at q h₀ h₁ h₂
  unfold err motion
  linarith only [h₀,h₁,h₂,congrArg ((s:ℤ)*·) q]

theorem span (hr : 2 ≤ r) (s : ℕ)
    (eq : ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1)) (i n : ℕ) :
    |∑ j ∈ range n, err t s r a u (i+3*j)| < (r:ℤ) := by
  have h : ∑ j ∈ range n, err t s r a u (i+3*j) =
      (remd r s a i:ℤ)-remd r s a (i+3*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,exact_error hr s eq,Nat.mul_succ,Nat.add_assoc i]
      omega
  rw [h,abs_lt]
  have h₀ : remd r s a i < r := Nat.mod_lt _ (by omega)
  have h₁ : remd r s a (i+3*n) < r := Nat.mod_lt _ (by omega)
  omega

/-- At scale 36, a pair of neighbours can even be partitioned into
at most 72 classes of the indicated sizes. This strengthening is an
extra restriction on the test loops. It is not needed for projection. -/
structure State where
  x : ℕ
  y : ℕ
  u : ℕ

def legal (t : ℕ) (a b : State) : Bool :=
  a.y == b.x && 0 < a.x && 0 < a.y && 0 < b.y && 0 < a.u && 0 < b.u &&
  ((a.x+a.u-1)/a.u+(a.y+b.u-1)/b.u ≤ 72) &&
  (a.y ≤ 72*b.u) && (a.x*b.u+a.y*a.u < 72*a.u*b.u + max a.u b.u) &&
  (106*t+b.u+min b.u t ≤ a.x+a.y+b.y) &&
  (a.x+a.y+b.y ≤ 106*t+b.u+max b.u t)

def gain (t : ℕ) (b : State) : ℤ := (b.u:ℤ)-t
def shift (t : ℕ) (a b : State) : ℤ := (a.x:ℤ)+a.y+b.y-108*(t:ℤ)

/-- The three phases have been added, which is legitimate when all
three copies of each local inequality are present. -/
def Pays (t : ℕ) (A B : ℝ) (P : State → ℝ) :=
  ∀ a b, legal t a b = true →
    P a ≤ P b + A*gain t b + B*shift t a b

def PhasePays (t : ℕ) (A B : ℝ) (P : ℕ → State → ℝ) :=
  ∀ i < 3, ∀ a b, legal t a b = true →
    P i a ≤ P (next i) b + A*gain t b + B*shift t a b

theorem collapse {A B : ℝ} {P : ℕ → State → ℝ} (h : PhasePays t A B P) :
    Pays t A B (fun a => (P 0 a + P 1 a + P 2 a)/3) := by
  intro a b e
  have h₀ := h 0 (by decide) a b e
  have h₁ := h 1 (by decide) a b e
  have h₂ := h 2 (by decide) a b e
  simp only [next, ite_true, ite_false, Nat.reduceEqDiff] at h₀ h₁ h₂
  linarith

def check (t : ℕ) (z : State) : State → List State → ℤ → ℤ → Bool
  | a, [], g, h => legal t a z && g == gain t z && h == shift t a z
  | a, b::ls, g, h =>
    legal t a b && check t z b ls (g-gain t b) (h-shift t a b)

def cycle (t : ℕ) (xs : List State) (g h : ℤ) :=
  match xs with
  | [] => false
  | a::ls => check t a a ls g h

theorem estimate {A B : ℝ} {P : State → ℝ} (pay : Pays t A B P)
    {g h : ℤ} {a z : State} {xs : List State} (ok : check t z a xs g h = true) :
    P a ≤ P z + A*g + B*h := by
  induction xs generalizing a g h with
  | nil =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
    rw [ok.1.2, ok.2]
    exact pay _ _ ok.1.1
  | cons b ls ih =>
    rw [check, Bool.and_eq_true] at ok
    have hb := ih ok.2
    push_cast at hb
    linarith only [pay _ _ ok.1,hb]

theorem total {A B : ℝ} {P : State → ℝ} (pay : Pays t A B P)
    {g h : ℤ} {xs : List State} (ok : cycle t xs g h = true) :
    0 ≤ A*g + B*h := by
  cases xs with
  | nil => simp [cycle] at ok
  | cons a xs => linarith only [estimate pay (show check t a a xs g h = true from ok)]

end E612.Odd.Table.Drift
