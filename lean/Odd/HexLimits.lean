import Odd.HexPlans

/-! Obstructions for this particular set of charges and masks only.
The rank lower bounds do not apply to graph claims. -/
namespace E612.Odd.Hex.Limits
variable {j h r : ℕ} {b : ℤ}

theorem ratio (ρ : Plan) : 2*area ρ ≤ (2*(ρ.radius:ℤ)+1)*(3*ρ.radius+2) := by
  unfold area
  linarith only [Int.natCast_nonneg ρ.radius]

theorem reach8 (pay : Funded ⟨Joint.T8.cfg,j,h,r,b⟩) : 2498 ≤ j := by
  let p : Plan := ⟨Joint.T8.cfg,j,h,r,b⟩
  have a : (2*(p.radius:ℤ)+1)*21954209362944 ≤ area p*2229984+b*(7-8) :=
    by
      have hit := pay.2.2.2 7 (by decide)
      norm_num [p, fee,edgeBound,incoming,orient,up,ticks,Joint.Spec.distance,Joint.Spec.credit,Joint.Spec.loss,Joint.Spec.budget, Joint.T8.cfg,Joint.T9.cfg] at hit ⊢
      exact hit
  have c : (2*(p.radius:ℤ)+1)*42315170789376 ≤ area p*3622656+b*(10-8) :=
    by
      have hit := pay.2.2.2 10 (by decide)
      norm_num [p, fee,edgeBound,incoming,orient,up,ticks,Joint.Spec.distance,Joint.Spec.credit,Joint.Spec.loss,Joint.Spec.budget, Joint.T8.cfg,Joint.T9.cfg] at hit ⊢
      exact hit
  have le : (2*(p.radius:ℤ)+1)*(2*(2*21954209362944+42315170789376)) ≤
      (2*(p.radius:ℤ)+1)*((3*p.radius+2)*(2*2229984+3622656)) := by
    linarith only [a,c,ratio p]
  have bound := le_of_mul_le_mul_left le (by omega : 0 < 2*(p.radius:ℤ)+1)
  unfold p Plan.radius at bound
  dsimp only at bound
  omega

theorem reach9 (pay : Funded ⟨Joint.T9.cfg,j,h,r,b⟩) : 22286 ≤ j := by
  let p : Plan := ⟨Joint.T9.cfg,j,h,r,b⟩
  have a : (2*(p.radius:ℤ)+1)*21146586737664 ≤ area p*239232+b*(8-9) :=
    by
      have hit := pay.2.2.2 8 (by decide)
      norm_num [p, fee,edgeBound,incoming,orient,up,ticks,Joint.Spec.distance,Joint.Spec.credit,Joint.Spec.loss,Joint.Spec.budget, Joint.T8.cfg,Joint.T9.cfg] at hit ⊢
      exact hit
  have c : (2*(p.radius:ℤ)+1)*102501483798528 ≤ area p*974016+b*(15-9) :=
    by
      have hit := pay.2.2.2 15 (by decide)
      norm_num [p, fee,edgeBound,incoming,orient,up,ticks,Joint.Spec.distance,Joint.Spec.credit,Joint.Spec.loss,Joint.Spec.budget, Joint.T8.cfg,Joint.T9.cfg] at hit ⊢
      exact hit
  have le : (2*(p.radius:ℤ)+1)*(2*(6*21146586737664+102501483798528)) ≤
      (2*(p.radius:ℤ)+1)*((3*p.radius+2)*(6*239232+974016)) := by
    linarith only [a,c,ratio p]
  have bound := le_of_mul_le_mul_left le (by omega : 0 < 2*(p.radius:ℤ)+1)
  unfold p Plan.radius at bound
  dsimp only at bound
  omega

theorem rank8 (pay : Funded ⟨Joint.T8.cfg,j,h,r,b⟩)
    (safe : Safe ⟨Joint.T8.cfg,j,h,r,b⟩) : 633137 ≤ r := by
  have := reach8 pay
  have off : 3*(j+27) < h := safe.2.2.2.2.2.1
  have test : 17088*r*29+2848*h*30+8544*j*29 < (9*8*r+3*h)*6907 :=
    by
      have hit := (safe.2.2.2.2.1 29 1 (by decide) (by decide)).2
      norm_num [Joint.cap, Joint.Spec.shift, Joint.Spec.radius,Joint.T8.cfg,Joint.T9.cfg,Nat.gcd] at hit ⊢
      exact hit
  omega

theorem rank9 (pay : Funded ⟨Joint.T9.cfg,j,h,r,b⟩)
    (safe : Safe ⟨Joint.T9.cfg,j,h,r,b⟩) : 8424353 ≤ r := by
  have := reach9 pay
  have off : 3*(j+26) < h := safe.2.2.2.2.2.1
  have test : 17088*r*58+2848*h*31+8544*j*29 < (9*9*r+3*h)*12249 :=
    by
      have hit := (safe.2.2.2.2.1 29 2 (by decide) (by decide)).2
      norm_num [Joint.cap, Joint.Spec.shift, Joint.Spec.radius,Joint.T8.cfg,Joint.T9.cfg,Nat.gcd] at hit ⊢
      exact hit
  omega

end E612.Odd.Hex.Limits
