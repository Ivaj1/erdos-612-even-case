import Odd.PrismPack
import Odd.JointTile

/-! The same pair of ranges works after reflection, including the
zero clamp. On a backward move the lower slope bound supplies both
supplementary inequalities. -/
namespace E612.Odd.Prism
open Adaptive
open Joint (Spec single back)
set_option maxHeartbeats 2600000

def Window (a : Spec) (w : ℕ) (z c g : ℤ) : Prop :=
  2*g ≤ top a w + z ∧
  2*(money a w:ℤ)+z ≤ 2*g + 2*c + top a w ∧
  (w < a.t ∨ both a w →
     (top a w:ℤ)+z ≤ 2*g+2*price a w ∧
     2*g+2*c+top a w ≤ 2*(money a w:ℤ)+2*price a w+z)

def Band (a : Spec) (i j k : ℕ) (s : ℤ) (g : Fees) :=
  ∀ w : ℕ, 1 ≤ w → w < 36 → w ≠ a.t → j ≤ single a w →
    Window a w (((k:ℤ)-i)*rate a w) (((w:ℤ)-a.t)*s) (g w)

variable {a : Spec} {i j k h w x d I J K : ℕ} {z c g : ℤ}

theorem Window.reflect (u : Window a w z c g)
    (clamp : 0 ≤ (money a w:ℤ)-g-c ∨ z=0) (hg : 0 ≤ g) :
    Window a w (-z) c (max 0 ((money a w:ℤ)-g-c)) := by
  unfold Window at *
  rcases clamp with nn|rfl
  · rw [max_eq_right nn]
    refine ⟨by omega,by omega,fun h => ?_⟩
    have := u.2.2 h
    omega
  · refine ⟨by omega,by omega,fun h => ?_⟩
    have := u.2.2 h
    omega

theorem Band.reflect {f : Fees} {s : ℤ} (u : Band a i j k s f)
    (hd : 33423 ≤ s) (hg : Joint.limits a f) :
    Band a k j i s (back a j s f) := by
  intro w hw hw' diff act
  have lo := hg w hw (by omega)
  have aux : 0 ≤ (money a w:ℤ) - f w - ((w:ℤ)-a.t)*s ∨ ((k:ℤ)-i)*rate a w=0 := by
    by_cases l : w < a.t
    · have := mul_nonpos_of_nonpos_of_nonneg (show (w:ℤ)-a.t ≤ 0 by omega)
        (show 0 ≤ s by omega)
      unfold money
      omega
    · right; simp [rate,l]
  have t := (u w hw hw' diff act).reflect aux lo.1
  rw [← neg_mul, neg_sub] at t
  unfold back
  rw [ite_eq_left (show w < 36 ∧ j ≤ single a w from ⟨hw',act⟩)]
  unfold money at t
  push_cast at t
  rwa [show (a.budget:ℤ)-f w-((w:ℤ)-a.t)*s+a.credit w =
            a.budget+a.credit w-f w-((w:ℤ)-a.t)*s by ring]

theorem Window.max {g' : ℤ} (u : Window a w z c g) (v : Window a w z c g') :
    Window a w z c (max g g') := by
  rcases max_choice g g' with e|e <;> rw [e] <;> assumption

theorem checked (ga : Good a) (q : band a i j k h d (lab x) = true)
    (hi : i ≤ I ∧ I < i+h) (hj : j ≤ J ∧ J < j+h) (hk : k ≤ K ∧ K < k+h)
    (lim : I+J+K ≤ 2848) (small : h ≤ 16)
    (hd : 33423 ≤ d) (hd' : d ≤ 131071) :
    Band a I J K d (fees x) := by
  intro w hw hw' diff act
  have chk := read ga q (by omega) (by omega) (by omega) small hd' hw hw' diff (hj.1.trans act)
  have gd : GoodAt a w := by
    have e : GoodAt a (w-1+1) := ga ⟨w-1,by omega⟩
    rwa [Nat.sub_add_cancel hw] at e
  have exacts := gd.2.2.2.2.2.2.2 diff
  have iu := Nat.mul_le_mul_left (rate a w) (show I ≤ i+h by omega)
  have ku := Nat.mul_le_mul_left (rate a w) (show K ≤ k+h by omega)
  have il := Nat.mul_le_mul_left (rate a w) hi.1
  have kl := Nat.mul_le_mul_left (rate a w) hk.1
  have be : base a w + top a w + 2*(w-a.t-18)*33423 = 2*money a w+400000 := by
    unfold base;omega
  have grow : (pos a w:ℤ)*d+2*(↑(w-a.t-18:ℕ):ℤ)*33423 ≤
      2*(((w:ℤ)-a.t)*d) + neg a w*d := by
    unfold pos neg
    by_cases l : w ≤ a.t
    · rw [Nat.sub_eq_zero_of_le l]
      push_cast
      rw [Nat.cast_sub l]
      simp
      exact le_of_eq (by ring)
    have e : ((w-a.t:ℕ):ℤ) = (w:ℤ)-a.t := by omega
    rw [Nat.sub_eq_zero_of_le (show a.t ≤ w by omega)]
    by_cases e' : w-a.t ≤ 18
    · rw [min_eq_left e', Nat.sub_eq_zero_of_le e']
      push_cast
      rw [e]; exact le_of_eq (by ring)
    rw [min_eq_right (by omega : 18 ≤ w-a.t)]
    push_cast
    have f : ((w-a.t-18:ℕ):ℤ) = (w:ℤ)-a.t-18 := by omega
    rw [f]
    linarith only [mul_le_mul_of_nonneg_left (show (33423:ℤ) ≤ d by omega)
      (show 0 ≤ (w:ℤ)-a.t-18 by omega)]
  dsimp only at chk
  obtain ⟨c1,c2,c3⟩ := chk
  zify at c1 c2 be iu ku il kl
  unfold fees
  refine ⟨?_,?_,?_⟩
  · linarith only [c1,iu,kl]
  · linarith only [c2,be,ku,il,grow]
  intro either
  rcases either with l|wide
  · have topEq : (top a w:ℤ) = money a w+(price a w:ℤ)+((a.t:ℤ)-w)*33423 := by
      simp only [top,ite_eq_left l,Nat.cast_add,Nat.cast_mul,Nat.cast_sub l.le,Nat.cast_ofNat]
    have u := mul_le_mul_of_nonneg_right (show (w:ℤ)-a.t ≤ 0 by omega)
      (show 0 ≤ (d:ℤ)-33423 by omega)
    constructor
    · linarith only [c2,be,ku,il,grow,topEq,u]
    · linarith only [c1,iu,kl,topEq,u]
  · obtain ⟨low,high⟩ := c3 wide
    have conditions := exacts.2.2 wide
    have r : rate a w = 0 := by unfold rate; rw [ite_eq_right (not_lt.mpr wide.1.le)]
    rw [r,Nat.cast_zero,mul_zero]
    have v := wide.2
    unfold gap at low
    unfold rim pos at high
    rw [min_eq_left conditions.1] at high
    zify [v.le, conditions.2,wide.1.le] at low high
    constructor <;> linarith only [low,high]

end E612.Odd.Prism
