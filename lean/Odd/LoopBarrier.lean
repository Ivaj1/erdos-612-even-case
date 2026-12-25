import Odd.LoopFilter

/-! A strict deficit can survive the area test and even the three
separate phase means. This is an obstruction for those averages only. -/
namespace E612.Odd.Flux.Barrier
open Scalar Finset
set_option maxHeartbeats 35000000
set_option maxRecDepth 8000

/-- Six sides of twenty triples each and a final short triangle. -/
def triple (k : ℕ) : ℕ × ℕ × ℕ :=
  let j := 5*(k%20)
  match k/20 with
  | 0 => (262,67+j,157-j)
  | 1 => (262-j,162+j,62)
  | 2 => (162-j,262,67+j)
  | 3 => (62,257-j,167+j)
  | 4 => (62+j,162-j,262)
  | 5 => (162+j,62,257-j)
  | _ => (262,61,162)

def a (i : ℕ) :=
  let v := triple (i%363/3)
  if i%3=0 then v.1 else if i%3=1 then v.2.1 else v.2.2

def u (i : ℕ) := a (i+362)+a i+a (i+1)-477
def slots (i : ℕ) := 504*a i/u i
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n+f n

theorem sum_eq (f : ℕ → ℕ) (n : ℕ) : (∑ i ∈ range n, f i) = total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ,ih,total]

theorem pa : Function.Periodic a 363 := by
  intro i
  unfold a
  rw [Nat.add_mod_right,show (i+363)%3=i%3 by omega]

theorem pu : Function.Periodic u 363 := by
  intro i
  unfold u
  rw [show i+363+362=i+362+363 by omega,show i+363+1=i+1+363 by omega,
    pa _,pa _,pa _]

theorem entries : ∀ i : Fin 363,
    0 < a i ∧ 0 < u i ∧ a i ≤ 36*u i ∧
    a i+a (i.val+1)+a (i.val+2)=477+u (i.val+1) ∧
    slots i * u i = 504*a i := by decide +kernel

theorem averages : ∀ i : Fin 3, total (fun j => slots (i.val+3*j)) 121 < 18*504*121 :=
  by decide +kernel

theorem deficit : failed 18 9 363 a := by
  rw [failed,sum_eq]
  decide +kernel

theorem sums :
    total a 363 = 58805 ∧ total u 363 = 3264 ∧
    total (fun i => a i*u i) 363 = 588760 ∧ total (neg 9 u) 363 = 303 :=
  by decide +kernel

theorem geometry : area 18 9 363 a u = 60001 ∧ mass 9 363 u = 303 := by
  have e (i) : cross 18 9 a u i =
      ((a i*u i:ℕ):ℚ)-9*(a i:ℚ)-162*(u i:ℚ)+1458 := by
    unfold cross;push_cast;ring
  have z := sum_congr (s₁:=range 363) rfl fun i _ => e i
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,
    ← Nat.cast_sum,← Nat.cast_sum,sum_const,card_range,nsmul_eq_mul,
    sum_eq,sum_eq,sum_eq,sums.2.2.1,sums.1,sums.2.1] at z
  unfold area mass
  rw [z,← Nat.cast_sum,sum_eq,sums.2.2.2]
  norm_num

theorem survives : passes 18 9 363 a u := by
  unfold passes
  rw [geometry.1,geometry.2]
  norm_num [cost]

theorem illegal : ¬Word (2*18) 477 363 a u := by
  intro h
  exact (by decide +kernel : ¬(a 2*u 3+a 3*u 2 ≤ 2*18*u 2*u 3)) (h.pair 2)

end E612.Odd.Flux.Barrier
