import Odd.ShearPlans
import Odd.HexLimits

/-! Obstruction for the current proof architecture. Keeping the positive
step fee and making the negative step free still forces a large rank. -/
namespace E612.Odd.Shear.Limits
open Hex (Safe Plan area)
variable {j h r : ℕ} {b : ℤ}

def price (p : Plan) (w : ℕ) := area p*(8544*p.s.credit w)+p.bias*((w:ℤ)-p.s.t)
def invoice (p : Plan) (w : ℕ) := (2*(p.radius:ℤ)+1)*Shear.fee p w

def relaxed (p : Plan) := 0 ≤ price p (p.s.t-1) ∧
  invoice p (p.s.t+1) ≤ price p (p.s.t+1)

private theorem cancel (p : Plan) {X Y : ℤ}
    (lo : (2*(p.radius:ℤ)+1)*X ≤ price p (p.s.t-1))
    (hi : invoice p (p.s.t+1) ≤ price p (p.s.t+1))
    (ht : 0 < p.s.t) (fee : Shear.fee p (p.s.t+1) = Y) :
    2*(X+Y) ≤ (3*(p.radius:ℤ)+2)*
      (8544*(p.s.credit (p.s.t-1)+(p.s.credit (p.s.t+1):ℤ))) := by
  unfold invoice at hi
  rw [fee] at hi
  unfold price at hi lo
  rw [Nat.cast_sub ht] at lo
  rw [Nat.cast_add] at hi
  have e := mul_le_mul_of_nonneg_right (Hex.Limits.ratio p)
    (show 0 ≤ 8544*((p.s.credit (p.s.t-1):ℤ)+p.s.credit (p.s.t+1)) by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*(p.radius:ℤ)+1 by positivity)
  push_cast at hi lo
  linarith only [e,hi,lo]

private theorem gate8 (safe : Safe ⟨Joint.T8.cfg,j,h,r,b⟩) :
    (1249 ≤ j → 318083 ≤ r) ∧ (1823 ≤ j → 462872 ≤ r) := by
  have off : 3*(j+27) < h := safe.2.2.2.2.2.1
  have test : 17088*r*29+2848*h*30+8544*j*29 < (9*8*r+3*h)*6907 :=
    by
      have hit := (safe.2.2.2.2.1 29 1 (by decide) (by decide)).2
      norm_num [Joint.cap, Joint.Spec.shift, Joint.Spec.radius,Joint.T8.cfg,Joint.T9.cfg,Nat.gcd] at hit ⊢
      exact hit
  omega

theorem free8 (safe : Safe ⟨Joint.T8.cfg,j,h,r,b⟩) (fund : relaxed ⟨Joint.T8.cfg,j,h,r,b⟩) : 318083 ≤ r := by
  let p : Plan := ⟨Joint.T8.cfg,j,h,r,b⟩
  have lo : (2*(p.radius:ℤ)+1)*0 ≤ price p (p.s.t-1) := by simpa using fund.1
  have test := cancel p lo fund.2 (by change 0 < 8; decide) (Y:=21965938019328)
    (by change Shear.fee eightPlan 9 = 21965938019328; decide +kernel)
  apply (gate8 safe).1
  norm_num [p,Plan.radius,Joint.T8.cfg,Joint.Spec.credit,Joint.Spec.loss,
    Joint.Spec.budget,Joint.Spec.distance] at test
  omega

theorem exact8 (safe : Safe ⟨Joint.T8.cfg,j,h,r,b⟩) (fund : Shear.Funded ⟨Joint.T8.cfg,j,h,r,b⟩) : 462872 ≤ r := by
  let p : Plan := ⟨Joint.T8.cfg,j,h,r,b⟩
  have low : Shear.fee p (p.s.t-1) = 10104884084736 := by
    change Shear.fee eightPlan 7 = 10104884084736
    decide +kernel
  have lp : invoice p (p.s.t-1) ≤ price p (p.s.t-1) :=
    fund.2.2.2 ⟨7,by decide⟩ (by decide)
  unfold invoice at lp
  rw [low] at lp
  have high : invoice p (p.s.t+1) ≤ price p (p.s.t+1) :=
    fund.2.2.2 ⟨9,by decide⟩ (by decide)
  have test := cancel p lp high (by change 0 < 8; decide) (Y:=21965938019328)
    (by change Shear.fee eightPlan 9 = 21965938019328; decide +kernel)
  apply (gate8 safe).2
  norm_num [p,Plan.radius,Joint.T8.cfg,Joint.Spec.credit,Joint.Spec.loss,
    Joint.Spec.budget,Joint.Spec.distance] at test
  omega

private theorem gate9 (safe : Safe ⟨Joint.T9.cfg,j,h,r,b⟩) :
    (11143 ≤ j → 4214089 ≤ r) ∧ (17044 ≤ j → 6443719 ≤ r) := by
  have off : 3*(j+26) < h := safe.2.2.2.2.2.1
  have test : 17088*r*58+2848*h*31+8544*j*29 < (9*9*r+3*h)*12249 :=
    by
      have hit := (safe.2.2.2.2.1 29 2 (by decide) (by decide)).2
      norm_num [Joint.cap, Joint.Spec.shift, Joint.Spec.radius,Joint.T8.cfg,Joint.T9.cfg,Nat.gcd] at hit ⊢
      exact hit
  omega

theorem free9 (safe : Safe ⟨Joint.T9.cfg,j,h,r,b⟩) (fund : relaxed ⟨Joint.T9.cfg,j,h,r,b⟩) : 4214089 ≤ r := by
  let p : Plan := ⟨Joint.T9.cfg,j,h,r,b⟩
  have lo : (2*(p.radius:ℤ)+1)*0 ≤ price p (p.s.t-1) := by simpa using fund.1
  have test := cancel p lo fund.2 (by change 0 < 9; decide) (Y:=21147852069888)
    (by change Shear.fee ninePlan 10 = 21147852069888; decide +kernel)
  apply (gate9 safe).1
  norm_num [p,Plan.radius,Joint.T9.cfg,Joint.Spec.credit,Joint.Spec.loss,
    Joint.Spec.budget,Joint.Spec.distance] at test
  omega

theorem exact9 (safe : Safe ⟨Joint.T9.cfg,j,h,r,b⟩) (fund : Shear.Funded ⟨Joint.T9.cfg,j,h,r,b⟩) : 6443719 ≤ r := by
  let p : Plan := ⟨Joint.T9.cfg,j,h,r,b⟩
  have low : Shear.fee p (p.s.t-1) = 11200734790656 := by
    change Shear.fee ninePlan 8 = 11200734790656
    decide +kernel
  have lp : invoice p (p.s.t-1) ≤ price p (p.s.t-1) :=
    fund.2.2.2 ⟨8,by decide⟩ (by decide)
  unfold invoice at lp
  rw [low] at lp
  have high : invoice p (p.s.t+1) ≤ price p (p.s.t+1) :=
    fund.2.2.2 ⟨10,by decide⟩ (by decide)
  have test := cancel p lp high (by change 0 < 9; decide) (Y:=21147852069888)
    (by change Shear.fee ninePlan 10 = 21147852069888; decide +kernel)
  apply (gate9 safe).2
  norm_num [p,Plan.radius,Joint.T9.cfg,Joint.Spec.credit,Joint.Spec.loss,
    Joint.Spec.budget,Joint.Spec.distance] at test
  omega

end E612.Odd.Shear.Limits
