import Odd.BalancedCycle
/-! Each of the three residue classes has exactly the same sum of
excesses. Their total variation forces a lower bound on the period. -/
namespace E612.Odd.Scalar
open Finset
variable {r k d t s n : ℕ} {a u : ℕ → ℕ}

theorem rotate_total (f : ℕ → ℕ) (rep : Function.Periodic f n) (i : ℕ) :
    ∑ j ∈ range n, f (i+j) = ∑ j ∈ range n, f j := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : Function.Periodic (fun j => f (i+j)) n :=
      fun j => by dsimp only;rw [← add_assoc,rep _]
    rw [← ih]
    have e := Circuit.shift h
    simpa only [show ∀ j, i.succ+j=i+(j+1) by intro j;omega] using e

theorem three (f : ℕ → ℕ) (s i : ℕ) :
    ∑ j ∈ range s, (f (i+3*j)+f (i+3*j+1)+f (i+3*j+2)) =
    ∑ j ∈ range (3*s), f (i+j) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ]
    simp only [← add_assoc]

theorem Word.orbit (h : Word k d (3*s) a u) (i : ℕ) :
    ∑ j ∈ range (3*s), a j = s*d + ∑ j ∈ range s, u (i+3*j+1) := by
  rw [← rotate_total a h.pa i,← three]
  simp_rw [h.eq]
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]

theorem Word.triple (h : Word k d n a u) : Word k d (3*n) a u :=
  ⟨by have := h.pos;omega,by simpa using h.pa.nat_mul 3, by simpa using h.pu.nat_mul 3,
   h.live,h.full,h.eq,h.rule⟩

theorem failed.triple (bad : failed r t n a) (rep : Function.Periodic a n) :
    failed r t (3*n) a := by
  unfold failed at *
  rw [show 3*n=n+(n+n) by omega,sum_range_add,sum_range_add]
  have e := rotate_total a rep n
  have f := rotate_total a rep (n+n)
  simp only [← add_assoc] at *
  rw [e,f,show r*t*(n+n+n)=r*t*n+(r*t*n+r*t*n) by ring]
  omega

theorem Word.drift (h : Word k d n a u) (i : ℕ) :
    a (i+3) + u (i+1) = a i + u (i+2) := by
  have e := h.eq (i+1)
  rw [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] at e
  have := h.eq i
  omega

theorem Word.down (h : Word k d n a u) (i j : ℕ) :
    a i ≤ a (i+3*j) + ∑ b ∈ range j, (u (i+3*b+1)-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,Nat.mul_succ,← add_assoc i]
    have e := h.drift (i+3*j)
    have := h.full (i+3*j+2)
    omega

theorem Word.reach (h : Word k d (3*s) a u) {B : ℕ}
    (eq : ∑ i ∈ range (3*s), a i = s*d+s+B) (i j : ℕ) (hj : j < s) :
    a i-B ≤ a (i+3*j) := by
  have lo := h.down i j
  have m : ∑ b ∈ range j, (u (i+3*b+1)-1) ≤ ∑ b ∈ range s, (u (i+3*b+1)-1) :=
    sum_le_sum_of_subset (range_mono hj.le)
  have e := h.orbit i
  have pay : ∑ b ∈ range s, u (i+3*b+1) = (∑ b ∈ range s, (u (i+3*b+1)-1)) + s := by
    have z := sum_congr (s₁:=range s) rfl (fun b _ => Nat.sub_add_cancel (h.full (i+3*b+1)))
    rwa [sum_add_distrib,sum_const,card_range,smul_eq_mul,Nat.succ_eq_add_one,zero_add,mul_one,eq_comm] at z
  omega

end E612.Odd.Scalar
