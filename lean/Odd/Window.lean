import Odd.Optimized

/-!
For each rank below 180 only a finite interval remains between the desired
uniform threshold and the elementary bounds of Arc. The tests below exhibit
parameters for each such pair. All rounding is exact integer arithmetic.
-/
namespace E612.Odd
open E612.Odd.Uniform

def fit (r t n a h m : ℕ) : Bool := decide (testTriple r t n a h m)

def rounded (r t n shift : ℕ) : Bool :=
  let d := t*(3*r-1)
  let h := (d-1)/(2*r-2)
  let b := cd d (16*r-18*n-2)
  let m := cd (d-2*z b n) h - shift
  let a := max b (cd (d-m*h) (12*n))
  fit r t n a h m

def standard (r t n a : ℕ) : Bool :=
  let d := t*(3*r-1)
  let h := d/(2*r-2)
  fit r t n a h (cd (d-2*z a n) h)

def extra (r t : ℕ) : Bool :=
  let n := r/9
  rounded r t (n+1) 1 || rounded r t (n+1) 0 || rounded r t n 1 ||
  rounded r t (n+2) 0 || rounded r t (n-3) 0 || rounded r t (n-1) 0 ||
  standard r t (r/18) ((t+4)/5) || standard r t n ((3*t+13)/14)

theorem extra_false {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (h : extra r t = true) :
    ¬Claim r (t*(3*r-1)) := by
  simp only [extra,Bool.or_eq_true,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h <;> simp only [rounded,standard,fit,decide_eq_true_eq] at h <;> exact testTriple_false hr ht h

def top (r : ℕ) : ℕ :=
  if 110 ≤ r then (5*(2*r-1)+1)/2 else
  if 39 ≤ r then 3*(2*r-1) else 12*(2*r-1)

def test (r t : ℕ) : Bool :=
  decide (closing r t) || rounded r t (r/9+1) 1 || decide (twoSlopes r t) || extra r t

theorem test_false {r t : ℕ} (hr : 9 ≤ r) (ht : 0 < t) (h : test r t = true) :
    ¬Claim r (t*(3*r-1)) := by
  simp only [test,Bool.or_eq_true,or_assoc] at h
  rcases h with h|h|h|h
  · exact closing_false (by omega) ht (of_decide_eq_true h)
  · simp only [rounded,fit,decide_eq_true_eq] at h
    exact testTriple_false (by omega) ht h
  · exact slopes_false (by omega) ht (of_decide_eq_true h)
  · exact extra_false (by omega) ht h

private def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && allBelow f i

private theorem get {f : ℕ → Bool} {n i : ℕ} (h : allBelow f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [allBelow,Bool.and_eq_true] at h
    by_cases e : i = j
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

private def row (r : ℕ) : Bool := allBelow (fun i => test r (419+i)) (top r-419)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
private theorem allRows : allBelow (fun i => row (9+i)) 171 = true := by decide +kernel

theorem window {r t : ℕ} (hr : 9 ≤ r) (ht : 419 ≤ t) :
    ¬Claim r (t*(3*r-1)) := by
  by_cases he : 180 ≤ r
  · exact Uniform.high_rank he ht
  by_cases hb : top r ≤ t
  · unfold top at hb
    split_ifs at hb with h₁ h₂
    · exact broad h₁ (by omega)
    · exact wider h₂ hb
    · exact Arc.four (by omega) hb
  apply test_false hr (by omega)
  have hrow : row r = true := by
    have eq : 9+(r-9) = r := by omega
    simpa only [eq] using get allRows (i := r-9) (by omega)
  unfold row at hrow
  have eq : 419+(t-419) = t := by omega
  simpa only [eq] using get hrow (i := t-419) (by omega)

end E612.Odd
