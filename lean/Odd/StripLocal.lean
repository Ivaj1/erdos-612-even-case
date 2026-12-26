import Odd.StripEnd

/-! Local transfer with the enlarged set of cuts. -/
namespace E612.Odd.Cross.Strip
open Scalar
set_option maxHeartbeats 3200000
variable {r d x y z p q w L R : ℕ}

structure Run (r d L x y z R p q w : ℕ) : Prop extends Window r d L x y z R p q w where
  incoming : lit r d L x
  outgoing : lit r d z R
  live : 0 < L ∧ 0 < x ∧ 0 < z ∧ 0 < R

structure Valid (r d : ℕ) (F : ℕ → ℕ → ℚ) : Prop where
  rank : 193 ≤ r
  deg : d=9*(3*r-1)
  size : ∀ x L, |F x L| ≤ reserve r (reach r d x L)
  move : ∀ {L x y z R p q w}, Run r d L x y z R p q w →
    F R z - F x L ≤ 2*((r:ℚ)+1)*cost r 9 p q w

def income (r d L x y z R p q w : ℕ) :=
  (if lit r d L x then half r d x p L else 0) +
  share (lit r d L x) (lit r d z R) (bond r d x p y q) +
  share (lit r d z R) (lit r d L x) (bond r d y q z w) +
  (if lit r d z R then half r d z w R else 0)

variable {F : ℕ → ℕ → ℚ} (v : Valid r d F)
include v

theorem Valid.off (stop : ¬ lit r d L x) : F x L = 0 := by
  have b : reach r d x L ≤ 0 := not_lt.mp (fun j => stop (flip.mp (active j)))
  have l := v.size x L
  unfold reserve at l
  rw [max_eq_left (by linarith),mul_zero] at l
  simpa using l

theorem transfer (live : 0 < L ∧ 0 < x ∧ 0 < z ∧ 0 < R) (h : Window r d L x y z R p q w) :
    F R z - F x L ≤ income r d L x y z R p q w := by
  have h₁ := h.left
  have h₂ := h.eq
  have h₃ := h.right
  have a := halves (r:=r) h.prev h₁
  have b := halves (r:=r) h.mid h₂
  have c := halves (r:=r) h.last h₃
  have hr := v.rank
  have hd := v.deg
  unfold income share
  by_cases l : lit r d L x
  · by_cases s : lit r d z R
    · have eq : (x:ℚ)+y+z+9 = (3:ℚ)*r*9+q := by
        exact_mod_cast (show x+y+z+9 = 3*r*9+q by
          rw [hd,Nat.mul_sub,Nat.mul_one,show 9*(3*r)=3*r*9 by ring] at h₂
          have := Nat.mul_le_mul_left 9 (show 1 ≤ 3*r by omega)
          rw [show 9*(3*r)=3*r*9 by ring] at this
          omega)
      have join : full r x p + full r y q + full r z w = 2*((r:ℚ)+1)*cost r 9 p q w := by
        unfold full cost
        linear_combination -2*((r:ℚ)+1)*eq
      have m := v.move ⟨h,l,s,live⟩
      simp only [ite_eq_left l,ite_eq_left s,bond]
      linarith only [m,join,a,b,c]
    have e : End r d R z y x L w q p :=
      ⟨⟨h.last,h.mid,h.prev,by omega,by omega,by omega,by
        rw [add_comm,mul_right_comm (2*r)]; exact h.two,by
        rw [add_comm,mul_right_comm (2*r)]; exact h.one⟩,hr,hd,flip.mp l,fun b => s (flip.mp b)⟩
    have price := (abs_le.mp (v.size x L)).1
    have eq : reach r d x L = reach r d L x := by
      unfold reach
      rw [min_comm (((d:ℚ)-2*x-L)/2)]
      congr 1
      · ring
      congr 1 <;> ring
    rw [eq] at price
    rw [v.off s]
    have pay := e.pay
    unfold boundary bond at pay
    simp only [ite_eq_left l,ite_eq_right s,bond]
    linarith only [pay,price,a]
  rw [v.off l]
  by_cases s : lit r d z R
  · have e : End r d L x y z R p q w := ⟨h,hr,hd,s,l⟩
    have price := (abs_le.mp (v.size R z)).2
    have pay := e.pay
    unfold boundary bond at pay
    simp only [ite_eq_right l,ite_eq_left s,bond]
    linarith only [pay,price,c]
  rw [v.off s]
  simp [s,l]
end E612.Odd.Cross.Strip
