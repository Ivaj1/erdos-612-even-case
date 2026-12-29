import LakeLoss
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

def fee (a x h : Int) := max 0 (12*(x+h)-a)-max 0 (12*x-a)
def pay (r x h : Int) := 120*h +
  1*fee (12*r) x h+
  1*fee (20*r) x h+
  1*fee (27*r) x h+
  3*fee (40*r) x h+
  6*fee (66*r) x h+
  19*fee (90*r) x h

theorem shift (i : 0≤h) (j : m≤h) (l : R≤x+m) (a : Int) :
    fee a R (h-m)≤fee a x h-(if a<12*x then 12*m else 0) := by
  unfold fee;split <;> omega

theorem transfer (hr : 16≤r) (i : 0≤h) (j : m≤h) (l : R≤x+m) :
    pay r R (h-m)≤pay r x h-12*(rate r x*m) := by
  have := shift i j l (12*r)
  have := shift i j l (20*r)
  have := shift i j l (27*r)
  have := shift i j l (40*r)
  have := shift i j l (66*r)
  have := shift i j l (90*r)
  unfold pay rate
  (repeat' split) <;> omega

theorem zero : pay r x 0=0 := by simp [pay,fee]
theorem charge (a : 0≤h) : 120*h≤pay r x h ∧ pay r x h≤492*h := by
  have f : ∀ b, 0≤fee b x h ∧ fee b x h≤12*h := by intro b;unfold fee;omega
  have := f (12*r)
  have := f (20*r)
  have := f (27*r)
  have := f (40*r)
  have := f (66*r)
  have := f (90*r)
  unfold pay;omega
end E612.Lake
