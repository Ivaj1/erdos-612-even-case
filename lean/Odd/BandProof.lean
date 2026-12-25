import Odd.BandSound
import Odd.DilateDrift

/-! Refinement of the common-scale argument in Odd.DilateProof.
For each projected shift retain its strict remainder test at a
possible rank. The input interval can include both endpoints. -/
namespace E612.Odd.Table.Band
open Finset Scalar Dilate
variable {r s t n i u w low high : ℕ} {a : ℕ → ℕ} {T : Table}

theorem required {u : ℕ → ℕ} (hr : 2 ≤ r) (s : ℕ)
    (lo : low ≤ r) (hi : r ≤ high)
    (eq : ∀ j, a j+a (j+1)+a (j+2)=t*(3*r-1)+u (j+1)) (i : ℕ) :
    allow low high s t (u (i+1))
        (proj r s a i+proj r s a (i+1)+proj r s a (i+2)) = true := by
  have e := Drift.exact_error hr s eq i
  let m := Drift.motion t s (proj r s a) i
  let A := (s:ℤ)*((u (i+1):ℤ)-t)
  change r*m-A=(remd r s a i:ℤ)-remd r s a (i+3) at e
  have h₀ : remd r s a i < r := Nat.mod_lt _ (by omega)
  have h₁ : remd r s a (i+3) < r := Nat.mod_lt _ (by omega)
  have l : min (low*(m-1)) (high*(m-1)) ≤ (r:ℤ)*(m-1) := by
    rcases le_total 0 (m-1) with h|h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_right (by omega) h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_right (by omega) h)
  have b : (r:ℤ)*(m+1) ≤ max (low*(m+1)) (high*(m+1)) := by
    rcases le_total 0 (m+1) with h|h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right (by omega) h)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right (by omega) h)
  unfold allow
  rw [decide_eq_true_eq]
  simp only [Int.natCast_add]
  change min (low*(m-1)) (high*(m-1)) < A ∧ A < max (low*(m+1)) (high*(m+1))
  rw [mul_sub (↑r:ℤ),mul_one] at l
  rw [mul_add (↑r:ℤ),mul_one] at b
  omega

private theorem repeated {f : ℕ → ℕ} (h : Function.Periodic f n) (k : ℕ) :
    ∑ i ∈ range (k*n), f i = k*∑ i ∈ range n, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, sum_range_add, Nat.succ_mul, Nat.add_comm (k*_)]
    simp_rw [Nat.add_comm n, h _]
    rw [ih]

private def turn : ℕ → ℕ
  | 0 => 0
  | i+1 => next (turn i)

private theorem turn_lt (i : ℕ) : turn i < 3 := by
  induction i with
  | zero => decide
  | succ i ih => exact next_lt ih

theorem via_table (ok : Checked T low high) (hl : low ≤ r) (hu : r ≤ high)
    (hk : T.k=2*s) (hh : T.h=2*t) (hs : T.R=t*(3*s-2)+2*T.U) (ht' : t ≤ T.U)
    (hr : 2 ≤ r) (ht : 0 < t) (lo : r ≤ s) (hi : s ≤ 2*r) :
    Claim r (t*(3*r-1)) := by
  by_contra neg
  obtain ⟨n,_,a,h,bad,_⟩ := (width_iff hr ht rfl).mp neg
  let u := excess (t*(3*r-1)) n a
  let b := proj r s a
  let P (i : ℕ) := min T.M (T.debt (turn i) (b i) (b (i+1)) (u i))
  have step (i : ℕ) : P i + 2*t ≤ P (i+1) + 2*u (i+1) := by
    have pos (j : ℕ) : 0 < b j := positive (by omega) lo (h.live j)
    obtain ⟨l,l'⟩ := triple hr lo hi (w:=u (i+1)) (h.eq i)
    let v := b i+b (i+1)+b (i+2)
    change t*(3*s-2)+u (i+1)+min (u (i+1)) t ≤ v at l
    change v < t*(3*s-2)+u (i+1)+min (u (i+1)) t+(u (i+1)-t+(t-u (i+1))+1) at l'
    have baseEq : base T = t*(3*s-2) := by unfold base; omega
    have half : T.h/2=t := by omega
    rw [← hh]
    apply transition (w:=u (i+1)) (v:=v) ok (turn_lt i) (h.full (i+1)) (pos i) (pos (i+1))
    · intro hu; omega
    · rw [start,baseEq,half]; exact l
    · rw [start,baseEq,count,half]; exact l'
    · rw [hk,Nat.mul_div_cancel_left _ (by decide : 0 < 2),half]
      exact required hr s hl hu h.eq i
    · exact Nat.lt_add_of_pos_right (pos (i+2))
    · rfl
    · rw [hk]; exact project_bound (by omega) s ((Hex.relax h).bound i)
    · rw [hk]; exact project_pair (by omega) s (h.full _) (h.full _) (h.pair i)
  have pref (k : ℕ) : k*(2*t) ≤ P k + 2*∑ i ∈ range k, u (i+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, sum_range_succ]; have := step k; omega
  have pu : Function.Periodic u n := h.pu
  have hu : Function.Periodic (fun i => u (i+1)) n := by
    intro i
    change u (i+n+1) = u (i+1)
    rw [show i+n+1=i+1+n by omega, pu (i+1)]
  let k := T.M+1
  have p := pref (k*n)
  rw [repeated hu k, Circuit.shift pu] at p
  have ne : ∑ i ∈ range n, u i < t*n := (Phase.deficit hr rfl h).mp bad
  have cap : P (k*n) ≤ T.M := min_le_left _ _
  have e := Nat.mul_le_mul_left k (Nat.succ_le_of_lt ne)
  rw [Nat.mul_succ] at e
  have e' : k = T.M+1 := rfl
  linarith only [e,p,cap,e']

end E612.Odd.Table.Band
