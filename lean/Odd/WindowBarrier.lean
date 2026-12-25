import Odd.WindowSpan

/-! Obstruction to a bounded amount of lookahead when the projection
scale is small compared with the rank. Only a relaxation is at issue. -/
namespace E612.Odd.Window
open Finset
open Table.Drift (motion)
variable {k s t r n i : ℕ} {b w : ℕ → ℕ}

structure Loop (k r s t n : ℕ) (b w : ℕ → ℕ) : Prop where
  periodic : Function.Periodic b n
  caps : Function.Periodic w n
  pos : ∀ i, 0 < b i
  full : ∀ i, 0 < w i
  pair : ∀ i, b (i+1)*w (i+1)+b (i+2)*w i ≤ 2*s*w i*w (i+1)
  test : Confined k r s t b w

def frozen (s t i : ℕ) := if i%3=0 then (3*t-2)*s else s
def frozenW (t i : ℕ) := if i%3=2 then 2*t else 2

theorem fixed_motion (s i : ℕ) (ht : 5 ≤ t) :
    motion t s (frozen s t) i = 0 := by
  unfold motion frozen
  have e : ((↑((3*t-2)*s:ℕ)):ℤ) = (3*(t:ℤ)-2)*s := by
    rw [Nat.cast_mul,Int.ofNat_sub (by omega : 2 ≤ 3*t)];push_cast;rfl
  split_ifs <;> first | omega | rw [e];ring

theorem fixed (hs : 2 ≤ s) (ht : 5 ≤ t) (hr : q k*s*t < r) :
    Loop k r s t 3 (frozen s t) (frozenW t) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i; unfold frozen;rw [Nat.add_mod_right]
  · intro i; unfold frozenW;rw [Nat.add_mod_right]
  · intro i;unfold frozen;split
    · exact Nat.mul_pos (by omega) (by omega)
    · omega
  · intro i;unfold frozenW;split <;> omega
  · intro i
    unfold frozen frozenW
    have e : (3*t-2)*s+2*s = 3*t*s := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    split_ifs <;> first | omega | nlinarith
  · intro i n hn
    exact small hr hn (fun j => by unfold frozenW; split <;> omega)
      (fun _ _ => fixed_motion _ _ ht)

theorem price (hs : 2 ≤ s) (ht : 5 ≤ t) {x y : ℕ} (hx : x ≤ s*t+1) (hy : y ≤ s*t+1) :
    x*(2*t)+y*(t-1) ≤ 2*s*(t-1)*(2*t) := by
  have e : s*t*(t-3) ≥ 3*t-1 := by
    have es : 2*t ≤ s*t := Nat.mul_le_mul_right _ hs
    have e := Nat.mul_le_mul_left (s*t) (by omega : 2 ≤ t-3)
    omega
  have h := Nat.add_le_add (Nat.mul_le_mul_right (2*t) hx) (Nat.mul_le_mul_right (t-1) hy)
  zify [show 1 ≤ t by omega,show 3 ≤ t by omega,show 1 ≤ 3*t by omega] at h e ⊢
  linarith only [h,e]

theorem alternating (hk : 0 < k) (hs : 2 ≤ s) (ht : 5 ≤ t) (hr : q k*s*t < r) :
    Loop k r s t (3*q k) (pulse k s t) (cap k t) := by
  have hst := Nat.mul_le_mul hs ht
  have m (i : ℕ) : 0 < pulse k s t i ∧ pulse k s t i ≤ s*t+1 := by
    have h := limited k i
    unfold pulse
    omega
  refine ⟨pulse_period _ _ _,cap_period _ _,fun i => (m i).1,?_,?_,confined hk hr hs ht⟩
  · intro i;unfold cap;split <;> omega
  · intro i
    have h₁ := (m (i+1)).2
    have h₂ := (m (i+2)).2
    have h := separated k i
    unfold cap
    split_ifs
    · exact (h ⟨by assumption,by assumption⟩).elim
    · rw [add_comm,mul_right_comm (2*s)]
      exact price hs ht h₂ h₁
    · exact price hs ht h₁ h₂
    · have hx : pulse k s t (i+1)+pulse k s t (i+2) ≤ 2*s*(2*t) := by
        rw [show 2*s*(2*t)=4*(s*t) by ring];omega
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ hx

/-- This condition is necessary for *any* telescoping proof on the
indicated loops, even if its potential has more state than two widths. -/
def Works (k r s t : ℕ) (A B : ℝ) :=
  ∀ n b w, Loop k r s t n b w →
    0 ≤ A * (∑ i ∈ range n, ((w i:ℤ)-t) : ℤ) +
        B * (∑ i ∈ range n, motion t s b i : ℤ)

theorem barrier {A B : ℝ} (hk : 0 < k) (hs : 2 ≤ s) (ht : 5 ≤ t)
    (hr : q k*s*t < r) (h : Works k r s t A B) :
    r*A + s*B ≤ 0 := by
  have fixedCost := h _ _ _ (fixed hs ht hr)
  have freeze : ∑ i ∈ range 3, ((frozenW t i:ℤ)-t) = 4-(t:ℤ) := by
    rw [sum_range_succ,sum_range_succ,sum_range_one]
    norm_num [frozenW]
    ring
  rw [freeze] at fixedCost
  simp only [fun i => fixed_motion s i ht,sum_const_zero,Int.cast_zero,mul_zero,add_zero,
    Int.cast_sub,Int.cast_ofNat,Int.cast_natCast] at fixedCost
  have a : A ≤ 0 := by
    by_contra! pos
    have ht' : (5:ℝ) ≤ t := by exact_mod_cast ht
    exact (not_lt_of_ge fixedCost) (mul_neg_of_pos_of_neg pos (by linarith))
  by_cases hb : B ≤ 0
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) a)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb)
  have active := h _ _ _ (alternating hk hs ht hr)
  have d : -(3:ℤ)*q k ≤ (∑ i ∈ range (3*q k), ((cap k t i:ℤ)-t)) := by
    have l := sum_le_sum (s:=range (3*q k)) (fun i _ =>
      show (-1:ℤ) ≤ (cap k t i:ℤ)-t by unfold cap;split <;> omega)
    rw [sum_const,card_range,nsmul_eq_mul] at l
    push_cast at l
    linarith only [l]
  have m : ∑ i ∈ range (3*q k), motion t s (pulse k s t) i ≤ (-1:ℤ) := by
    have hst := Nat.mul_le_mul hs ht
    simp_rw [fun i => triples k i hk (by omega : 2 ≤ s*t),sum_neg_distrib]
    have one : impulse k (3*k)=1 := by
      unfold impulse
      rw [Nat.mod_eq_of_lt (by unfold q;omega),ite_eq_left rfl]
    have use := single_le_sum (f:=impulse k) (s:=range (3*q k))
      (fun i _ => by unfold impulse;split <;> omega) (mem_range.mpr (by unfold q;omega : 3*k < 3*q k))
    omega
  have bd : B ≤ -(3:ℝ)*q k*A := by
    have hd := mul_le_mul_of_nonpos_left (Int.cast_le (R:=ℝ) |>.mpr d) a
    have hm := mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℝ) |>.mpr m) (le_of_not_ge hb)
    push_cast at hd hm active
    linarith only [active,hd,hm]
  have left : (3:ℝ)*q k*s ≤ r := by
    have l : 3*q k*s ≤ r := by
      rw [mul_assoc,mul_comm 3]
      exact le_trans (Nat.mul_le_mul_left _ (by omega : 3 ≤ t)) hr.le
    exact_mod_cast l
  linarith only [mul_le_mul_of_nonpos_right left a,
    mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg (α:=ℝ) s)]

end E612.Odd.Window
