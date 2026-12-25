import Odd.Interpolation
import Odd.Peak
import Odd.MarkTest
import Odd.ShortRanks

/-! A scalar search with proved upper and lower length bounds. The
outer-cap condition is checked only at one isolated light pair. -/
namespace E612.Odd.Scalar
open Phase
variable {r t d n : ℕ} {a u : ℕ → ℕ}

def cutoff (t : ℕ) := (3*t-1)/2

theorem admissible (hr : 17 ≤ r) (ht : 5 ≤ t) (ht' : t ≤ 9) (hd : d=t*(3*r-1)) :
    0 < cutoff t ∧ cutoff t ≤ 16 ∧ 2*r*cutoff t ≤ d := by
  unfold cutoff
  have up := Nat.mul_le_mul_left r (show 2*((3*t-1)/2)+1 ≤ 3*t by omega)
  rw [mul_add,mul_one] at up
  rw [hd,Nat.mul_sub,mul_one]
  have e : 2*r*((3*t-1)/2)+t ≤ t*(3*r) := by linarith only [up,hr,ht']
  omega

def Outer (d t n : ℕ) (a u : ℕ → ℕ) :=
  ∃ i < n, small d a (i+1) ∧ (cutoff t < u i ∨ cutoff t < u (i+3))

def candidate (r t d n : ℕ) (a : ℕ → ℕ) :=
  0 < n ∧ n ≤ Mark.states d (Mark.limit r d) ∧ longEnough r t n ∧
  Function.Periodic a n ∧ (∀ i, a i ≤ 2*d) ∧ listOK (2*r) d n a ∧
  failed r t n a ∧ Outer d t n a (excess d n a)

theorem candidate.word (h : candidate r t d n a) : Word (2*r) d n a (excess d n a) :=
  (list_iff h.1 h.2.2.2.1).mp h.2.2.2.2.2.1

theorem candidate.bad (h : candidate r t d n a) : failed r t n a := h.2.2.2.2.2.2.1

theorem search_iff (hr : 17 ≤ r) (ht : 5 ≤ t) (ht' : t ≤ 9) (hd : d=t*(3*r-1)) :
    ¬Claim r d ↔ ∃ n a, candidate r t d n a := by
  have r2 : 2 ≤ r := by omega
  have t1 : 0 < t := by omega
  constructor
  · intro no
    obtain ⟨n,le,a,h,f,b⟩ := (Mark.word_iff r2 t1 hd).mp no
    obtain ⟨lo,hi,span⟩ := admissible hr ht ht' hd
    exact ⟨n,a,h.pos,le,h.length r2 t1 hd f,h.pa,b,(list_iff h.pos h.pa).mpr h,f,
      h.peak r2 hd f lo hi span⟩
  rintro ⟨n,a,h⟩
  exact h.word.refute r2 t1 hd h.bad

theorem no_small_caps (hr : 17 ≤ r) (ht : 5 ≤ t) (ht' : t ≤ 9) (hd : d=t*(3*r-1))
    (h : Word (2*r) d n a u) (low : ∀ i, u i ≤ cutoff t) :
    r*t*n ≤ ∑ i ∈ Finset.range n, a i := by
  by_contra! bad
  obtain ⟨lo,hi,span⟩ := admissible hr ht ht' hd
  obtain ⟨i,_,_,either⟩ := h.peak (by omega) hd bad lo hi span
  exact either.elim (not_lt_of_ge (low i)) (not_lt_of_ge (low (i+3)))

theorem candidate.block (hr : 2 ≤ r) (ht : 0 < t) (hd : d=t*(3*r-1)) (h : candidate r t d n a)
    {s : ℕ} (hs : 2 ≤ s) (yes : Claim s (t*(3*s-1))) (m : ℕ → ℕ)
    (per : Function.Periodic m (3*n)) :
    ¬project d (2*s) (t*(3*s-1)) a (excess d n a) m := by
  intro ok
  exact change_rank hr ht hd hs rfl h.word.triple (h.bad.triple h.word.pa)
    (dvd_mul_right _ _) per ok yes
end E612.Odd.Scalar
