import Odd.WaveWord

/-! A local triple with equal pairs of widths at its two boundaries.
The two occurrences have different outer excesses. -/
namespace E612.Odd.Discharge.Seam
open Scalar Wave

def six (a b c d e f i : ℕ) :=
  if i%6=0 then a else if i%6=1 then b else if i%6=2 then c else
  if i%6=3 then d else if i%6=4 then e else f

theorem per (a b c d e f : ℕ) : Function.Periodic (six a b c d e f) 6 :=
  fun i => by simp [six]

theorem on_period (p : ℕ → Prop) (w : Function.Periodic p 6) (h : ∀ i < 6, p i) :
    ∀ i, p i := fun i => (periodic_mod w i) ▸ h (i%6) (Nat.mod_lt _ (by decide))

variable {r t B x y d c : ℕ}

def widths (d y x B : ℕ) := six d y x B y x
def caps (t y x : ℕ) := six (x+y) (x+y) (t-1) (t-1) (t-1) (x+y)
def use (r c : ℕ) := six 2 1 (2*r-c) c (2*r-c) 1

structure Fit (r t d x y B c : ℕ) : Prop where
  band : Band r t d
  eq : x+y+B=d+(t-1)
  xpos : 0 < x
  ypos : 0 < y
  bpos : 0 < B
  classLow : 1 ≤ c
  classHigh : c ≤ r
  dfit : d ≤ 2*(x+y)
  xfit : x ≤ (2*r-c)*(t-1)
  yfit : y ≤ (2*r-c)*(t-1)
  bfit : B ≤ c*(t-1)

namespace Fit
variable (h : Fit r t d x y B c)
include h

theorem sizes (i : ℕ) :
    0 < widths d y x B i ∧ 0 < caps t y x i ∧
      widths d y x B i ≤ use r c i * caps t y x i := by
  have := h.xpos;have := h.ypos;have := h.bpos;have := h.band.bot
  have := h.xfit;have := h.yfit;have := h.bfit;have := h.dfit
  have dp : 0 < d := by
    linarith only [Nat.mul_le_mul_right t h.band.rank,h.band.total,h.band.bot]
  unfold widths caps use six
  split_ifs <;> omega

theorem slots (i : ℕ) : use r c i+use r c (i+1) ≤ 2*r := by
  have := h.classLow;have := h.classHigh;have := h.band.rank
  apply on_period (fun j => use r c j+use r c (j+1) ≤ 2*r) _ _ i
  · intro j;dsimp only
    have p : Function.Periodic (use r c) 6 := per _ _ _ _ _ _
    rw [show j+6+1=j+1+6 by omega,p _,p _]
  intro j hj
  interval_cases j <;> norm_num [use,six] <;> omega

theorem word : Word (2*r) d 6 (widths d y x B) (caps t y x) := by
  let a := widths d y x B
  let u := caps t y x
  have pa : Function.Periodic a 6 := per _ _ _ _ _ _
  have pu : Function.Periodic u 6 := per _ _ _ _ _ _
  refine ⟨by decide,pa,pu,fun i => (h.sizes i).1,fun i => (h.sizes i).2.1,?_,?_⟩
  · apply on_period (fun i => a i+a (i+1)+a (i+2)=d+u (i+1))
    · intro j;dsimp only
      rw [show j+6+1=j+1+6 by omega,show j+6+2=j+2+6 by omega,pa _,pa _,pa _,pu _]
    intro j hj
    have := h.eq
    interval_cases j <;> norm_num [a,u,widths,caps,six] <;> omega
  intro i
  have l := h.slots i; have s := h.slots (i+1)
  have w : use r c (i+1) ≤ 2*r := by omega
  exact feasible w
    ((h.sizes i).2.2.trans (Nat.mul_le_mul_right _ (by omega))) (h.sizes _).2.2
    ((h.sizes (i+2)).2.2.trans (Nat.mul_le_mul_right _ (by change use r c (i+1+1) ≤ _;omega)))

end Fit

theorem block (b : Band r t d) :
    ∃ a u, Word (2*r) d 6 a u ∧ listOK (2*r) d 6 a ∧
      a 1=a 4 ∧ a 2=a 5 ∧ u 2=t-1 ∧ u 3=t-1 ∧ u 4=t-1 ∧
      r*(t-4)<a 3+t-1 ∧ 2*r*(t-1)<a 1+a 2 ∧ r*t*6 < ∑ i ∈ Finset.range 6, a i := by
  have := b.rank;have := b.bot;have := b.top;have z := b.total
  let c := r*(t-4)/(t-1)
  let B := c*(t-1)
  let x := (2*r-c)*(t-1)
  let y := r*(t+2)-1
  have v : 0 < t-1 := by omega
  have ht := Nat.mul_le_mul_left r b.bot
  have sb : B ≤ r*(t-4) := Nat.div_mul_le_self _ _
  have er : r*(t-4) < (c+1)*(t-1) := (Nat.div_lt_iff_lt_mul v).mp (by unfold c;omega)
  have hh : r*(t-4) < B+(t-1) := by rwa [Nat.succ_mul] at er
  have h1 : 1 ≤ c := (Nat.le_div_iff_mul_le v).mpr (by
    have := Nat.le_mul_of_pos_right r (by omega : 0 < t-4);omega)
  have h2 : c ≤ r := Nat.le_of_mul_le_mul_right
    (sb.trans (Nat.mul_le_mul_left _ (by omega : t-4 ≤ t-1))) v
  have l : 0 < B := Nat.mul_pos h1 v
  have add : x+B=2*r*(t-1) := by
    unfold x B
    rw [← add_mul,Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_sub,mul_one] at add
  rw [Nat.mul_sub,show r*4=4*r by ring] at sb hh
  rw [show r*5=5*r by ring] at ht
  rw [mul_assoc] at z add
  have ey : y = r*t+2*r-1 := by unfold y;rw [mul_add,mul_comm r 2]
  have h : Fit r t d x y B c := ⟨b,by omega,by omega,by omega,l,h1,h2,by omega,
    le_rfl,show y ≤ x by omega,le_rfl⟩
  have w := h.word
  refine ⟨_,_,w,(list_iff w.pos w.pa).mpr (by rwa [← w.unique]),rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · change r*(t-4)<B+t-1
    rw [Nat.mul_sub,mul_comm r 4];omega
  · change 2*r*(t-1)<y+x
    rw [Nat.mul_sub,mul_one,mul_assoc];omega
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  change r*t*6 < d+y+x+B+y+x
  omega


/-- An arbitrary real function of the two boundary widths cannot even
pay a fixed weighted average of all three excesses on every block. -/
theorem no_transfer (b : Band r t d) (F : ℕ → ℕ → ℝ) (l m n : ℝ) (pos : 0 < l+m+n) :
    ¬∀ a u, Word (2*r) d 6 a u →
      (l+m+n)*t + F (a 4) (a 5) ≤ l*u 2 + m*u 3 + n*u 4 + F (a 1) (a 2) := by
  obtain ⟨a,u,w,_,e,f,h,i,j,_⟩ := block b
  intro yes
  have z := yes a u w
  rw [h,i,j,e,f,Nat.cast_sub (show 1 ≤ t by have := b.bot;omega),Nat.cast_one] at z
  linarith only [z,pos]

end E612.Odd.Discharge.Seam
