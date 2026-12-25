import Odd.WindowPulse

namespace E612.Odd.Window
open Finset
open Table.Drift (motion)
variable {k s t i n r : ℕ} {b w : ℕ → ℕ}

def errorAt (r s t : ℕ) (b w : ℕ → ℕ) (i : ℕ) : ℤ :=
  r*motion t s b i-s*((w i:ℤ)-t)

def Confined (k r s t : ℕ) (b w : ℕ → ℕ) :=
  ∀ i n, n ≤ k → |∑ j ∈ range n, errorAt r s t b w (i+3*j)| < (r:ℤ)

theorem genuine (hr : 2 ≤ r) (k s : ℕ)
    (eq : ∀ i, b i+b (i+1)+b (i+2)=t*(3*r-1)+w (i+1)) :
    Confined k r s t (Table.Dilate.proj r s b) (fun i => w (i+1)) :=
  fun i n _ => Table.Drift.span hr s eq i n

theorem same_block {j l : ℕ} (hj : j < k) (hl : l < k)
    (hit : (i+3*j)%q k=3*k) :
    (i+3*l)%q k + 3*j = 3*k + 3*l := by
  let m := (i+3*j)/q k
  have hd : 3*k + m*q k = i+3*j := by
    have h := Nat.mod_add_div (i+3*j) (q k)
    rw [hit,mul_comm (q k)] at h
    exact h
  have ee : i+3*l = (3*k+3*l-3*j)+m*q k := by omega
  rw [ee,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by unfold q; omega)]
  omega

theorem small {i n : ℕ} (hr : q k*s*t < r) (hn : n ≤ k)
    (hw : ∀ i, w i ≤ 2*t) (flat : ∀ j < n, motion t s b (i+3*j)=0) :
    |∑ j ∈ range n, errorAt r s t b w (i+3*j)| < (r:ℤ) := by
  have le : n*s*t < r := lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold q; omega : n ≤ q k))) hr
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _) _
  have val : (∑ _j ∈ range n, (s:ℤ)*t) < (r:ℤ) := by
    rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
    exact_mod_cast le
  refine lt_of_le_of_lt (sum_le_sum ?_) val
  intro j hj
  rw [errorAt,flat _ (mem_range.mp hj),mul_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg
    (Int.natCast_nonneg s)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by have := hw (i+3*j);omega)) (by omega)

theorem confined (hk : 0 < k) (hr : q k*s*t < r) (hs : 2 ≤ s) (ht : 5 ≤ t) :
    Confined k r s t (pulse k s t) (cap k t) := by
  have hst : 2 ≤ s*t := hs.trans (Nat.le_mul_of_pos_right _ (by omega))
  intro i n hn
  by_cases hit : ∃ j < n, (i+3*j)%q k=3*k
  case neg =>
    refine small hr hn (fun v => by unfold cap; split <;> omega) ?_
    intro j hj
    rw [triples k _ hk hst,impulse,ite_eq_right (fun e => hit ⟨j,hj,e⟩),neg_zero]
  obtain ⟨j,hj,he⟩ := hit
  have ed : ∑ l ∈ range n, errorAt r s t (pulse k s t) (cap k t) (i+3*l) =
      ∑ l ∈ range n, ((s:ℤ)-if l=j then (r:ℤ) else 0) := by
    apply sum_congr rfl
    intro l hl
    have h := same_block (i:=i) (by omega) (lt_of_lt_of_le (mem_range.mp hl) hn) he
    have lc : low k (i+3*l) := by unfold low;omega
    rw [errorAt,triples k _ hk hst,impulse,cap,ite_eq_left lc,
      Int.ofNat_sub (by omega : 1 ≤ t),Int.natCast_one]
    by_cases eq : l=j
    · rw [eq,ite_eq_left he,ite_eq_left rfl]; ring
    · rw [ite_eq_right (by omega : ¬(i+3*l)%q k=3*k),ite_eq_right eq]; ring
  have le : n*s < r := lt_of_le_of_lt
    ((Nat.mul_le_mul_right _ (by unfold q; omega : n ≤ q k)).trans
      (Nat.le_mul_of_pos_right _ (by omega))) hr
  have pos := Nat.mul_pos (by omega : 0 < n) (by omega : 0 < s)
  rw [ed,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq',
    ite_eq_left (mem_range.mpr hj),abs_lt,← Int.natCast_mul]
  omega

end E612.Odd.Window
