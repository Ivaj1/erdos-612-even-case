import Odd.CrossEnd

/-! The two cuts of a window are three steps apart. Each active cut
receives the half associated with the endpoint inside the window.
The two intermediate edges contribute either their full charge or half
a charge. No comparisons between the three widths are needed. -/
namespace E612.Odd.Cross
open Scalar
set_option maxHeartbeats 3200000
variable {r d t x y z p q w L R : ℕ}

structure Window (r d L x y z R p q w : ℕ) : Prop where
  prev : 0 < p
  mid : 0 < q
  last : 0 < w
  left : L+x+y=d+p
  eq : x+y+z=d+q
  right : y+z+R=d+w
  one : x*q+y*p ≤ 2*r*p*q
  two : y*w+z*q ≤ 2*r*q*w

structure Run (r d L x y z R p q w : ℕ) : Prop extends Window r d L x y z R p q w where
  incoming : 2*(L+x)<d
  outgoing : 2*(z+R)<d

def cost (r t p q w : ℕ) : ℚ := r*((p:ℚ)+q+w-3*t)+t-q

def room (r d x L : ℕ) := allowance r ((d:ℚ)/2-x-L)

structure Valid (r t d : ℕ) (F : ℕ → ℕ → ℚ) : Prop where
  rank : 193 ≤ r
  mul : t=8 ∨ t=9
  deg : d=t*(3*r-1)
  size : ∀ x L, |F x L| ≤ room r d x L
  move : ∀ {L x y z R p q w}, Run r d L x y z R p q w →
    F R z - F x L ≤ 2*((r:ℚ)+1)*cost r t p q w

def share (b e : Prop) [Decidable b] [Decidable e] (c : ℚ) : ℚ :=
  if b then c else if e then c/2 else 0

def income (r d L x y z R p q w : ℕ) :=
  (if 2*(L+x)<d then half r d x p L else 0) +
  share (2*(L+x)<d) (2*(z+R)<d) (bond r d x p y q) +
  share (2*(z+R)<d) (2*(L+x)<d) (bond r d y q z w) +
  (if 2*(z+R)<d then half r d z w R else 0)

variable {F : ℕ → ℕ → ℚ} (v : Valid r t d F)
include v

theorem Valid.off (stop : d ≤ 2*(L+x)) : F x L = 0 := by
  have b : (d:ℚ) ≤ 2*((L:ℚ)+x) := by exact_mod_cast stop
  have l := v.size x L
  unfold room allowance at l
  rw [max_eq_left (by linarith),mul_zero] at l
  simpa using l

theorem transfer (h : Window r d L x y z R p q w) :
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
  by_cases l : 2*(L+x)<d
  · by_cases s : 2*(z+R)<d
    · have eq : (x:ℚ)+y+z+t = (3:ℚ)*r*t+q := by
        exact_mod_cast (show x+y+z+t = 3*r*t+q by
          rw [hd,Nat.mul_sub,Nat.mul_one,show t*(3*r)=3*r*t by ring] at h₂
          have := Nat.mul_le_mul_left t (show 1 ≤ 3*r by omega)
          rw [show t*(3*r)=3*r*t by ring] at this
          omega)
      have join : full r x p + full r y q + full r z w = 2*((r:ℚ)+1)*cost r t p q w := by
        unfold full cost
        linear_combination -2*((r:ℚ)+1)*eq
      have m := v.move ⟨h,l,s⟩
      simp only [ite_eq_left l,ite_eq_left s,bond]
      linarith only [m,join,a,b,c]
    have e : End r t d z y x w q p :=
      ⟨hr,v.mul,hd,h.last,h.mid,h.prev,by omega,by
        rw [add_comm,mul_right_comm (2*r)]; exact h.two,by
        rw [add_comm,mul_right_comm (2*r)]; exact h.one,by omega,by omega⟩
    have eq : room r d x L = allowance r (depth d y p) := by
      have f : (L:ℚ)+x+y=d+p := by exact_mod_cast h₁
      unfold room depth;congr 1;linarith
    have price := (abs_le.mp (v.size x L)).1
    rw [eq] at price
    rw [v.off (L:=z) (x:=R) (by omega)]
    have pay := e.pay
    unfold boundary bond at pay
    simp only [ite_eq_left l,ite_eq_right s,bond]
    linarith only [pay,price,a]
  rw [v.off (not_lt.mp l)]
  by_cases s : 2*(z+R)<d
  · have e : End r t d x y z p q w :=
      ⟨hr,v.mul,hd,h.prev,h.mid,h.last,h₂,h.one,h.two,by omega,by omega⟩
    have eq : room r d R z = allowance r (depth d y w) := by
      have f : (y:ℚ)+z+R=d+w := by exact_mod_cast h₃
      unfold room depth;congr 1;linarith
    have price := (abs_le.mp (v.size R z)).2
    rw [eq] at price
    have pay := e.pay
    unfold boundary bond at pay
    simp only [ite_eq_right l,ite_eq_left s,bond]
    linarith only [pay,price,c]
  rw [v.off (L:=z) (x:=R) (by omega)]
  simp [s,l]
end E612.Odd.Cross
