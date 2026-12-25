import Odd.LoopLower
import Odd.LoopUpper

/-! A uniform obstruction for all ranks and all multipliers at least
two. The triple repetition is only needed for periods not divisible by 3. -/
namespace E612.Odd.Flux
open Scalar Finset
variable {r t d n s : ℕ} {a u : ℕ → ℕ}
set_option maxHeartbeats 2500000

theorem cost_pos (hr : 2 ≤ r) (ht : 2 ≤ t) : 0 < cost r t := by
  have a : (2:ℚ) ≤ r := by exact_mod_cast hr
  have b : (2:ℚ) ≤ t := by exact_mod_cast ht
  unfold cost
  exact div_pos (by nlinarith) (by linarith)

def passes (r t n : ℕ) (a u : ℕ → ℕ) : Prop :=
  let M := mass t n u
  let A := area r t n a u
  cost r t < M ∧ 2*(cost r t)^2 < 3*(r:ℚ)*n ∧
  2*cost r t*M < 3*A ∧ 3*A ≤ 2*M^2

theorem test (h : Word (2*r) d (3*s) a u) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hd : d=t*(3*r-1)) (bad : failed r t (3*s) a) : passes r t (3*s) a u := by
  let M := mass t (3*s) u
  let A := area r t (3*s) a u
  let L := cost r t
  have lm : 0 < L := cost_pos hr ht
  have q : 2*L*M < 3*A := travel h hr ht hd bad
  have p : 3*A ≤ 2*M^2 := upper h hr hd bad
  have m0 : 0 ≤ M := sum_nonneg fun _ _ => by positivity
  have m : L < M := by
    by_contra! e
    nlinarith only [p,q,mul_le_mul_of_nonneg_right e m0]
  refine ⟨m,?_,q,p⟩
  have m' := lm.trans m
  have lt := tangent h hr ht hd bad (div_pos m' lm)
  change 4*(M/L)*L*M < 3*A+3*(M/L)^2*r*(↑(3*s:ℕ):ℚ) at lt
  field_simp at lt
  apply lt_of_mul_lt_mul_right _ (sq_nonneg M)
  change 2*L^2*M^2 < 3*(r:ℚ)*(↑(3*s:ℕ):ℚ)*M^2
  linarith only [lt,mul_le_mul_of_nonneg_right p (sq_nonneg L)]

/-- A short list of necessary inequalities, evaluated on the original
word if its length is divisible by three, and on three copies otherwise. -/
def screen (r t n : ℕ) (a u : ℕ → ℕ) :=
  if n%3=0 then passes r t n a u else passes r t (3*n) a u

theorem necessary (h : Word (2*r) d n a u) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hd : d=t*(3*r-1)) (bad : failed r t n a) : screen r t n a u := by
  unfold screen
  split
  next e =>
    obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero e
    exact test h hr ht hd bad
  exact test h.triple hr ht hd (bad.triple h.pa)

theorem graph (hr : 2 ≤ r) (ht : 2 ≤ t) (hd : d=t*(3*r-1)) :
    ¬Claim r d ↔ ∃ n ≤ Loads.limit d t, ∃ a, Word (2*r) d n a (excess d n a) ∧
      failed r t n a ∧ (∀ i, a i ≤ 2*d) ∧ screen r t n a (excess d n a) := by
  rw [width_iff hr (by omega : 0 < t) hd]
  constructor
  · rintro ⟨n,e,a,h,bad,b⟩
    exact ⟨n,e,a,h,bad,b,necessary h hr ht hd bad⟩
  rintro ⟨n,e,a,h,bad,b,_⟩
  exact ⟨n,e,a,h,bad,b⟩

end E612.Odd.Flux
