import Odd.JointShift
import Odd.JointT8Vertices
import Odd.JointT9Vertices

/-! Lower bounds for this certificate method, not for the graph problem.
Keep the integer masks, crossing losses and credits. Allow an arbitrary
total bias, radius and offset with the same phase and displacement rule. -/
namespace E612.Odd.Joint
namespace Limits

def funded (ρ : Spec) (j : ℕ) (b : ℤ) :=
  ∀ w : Fin 36, 2*(ρ.distance w.val:ℤ)*(ρ.shock w.val+(ρ.credit w.val:ℤ)) ≤
    ((2:ℤ)*j+1)*ρ.credit w.val+b*((w.val:ℤ)-ρ.t)

def fitsMask (ρ : Spec) (j h r : ℕ) :=
  ∀ u w : Fin 36, 0 < u.val → 0 < w.val →
    17088*r*(u.val*w.val) + 2848*h*(u.val+w.val) + 8544*j*max u.val w.val <
      (9*ρ.t*r+3*h)*((joint ρ u.val w.val / Nat.gcd u.val w.val+1)*Nat.gcd u.val w.val)

variable {j h r : ℕ} {b : ℤ}

theorem reach8 (funds : funded T8.cfg j b) : 3745 ≤ j := by
  have a : (2:ℤ)*1*902160 ≤ (2*j+1)*261 + b*(7-8) := funds 7
  have c : (2:ℤ)*2*869422 ≤ (2*j+1)*424 + b*(10-8) := funds 10
  omega

theorem reach9 (funds : funded T9.cfg j b) : 33425 ≤ j := by
  have a : (2:ℤ)*1*868970 ≤ (2*j+1)*28 + b*(8-9) := funds 8
  have c : (2:ℤ)*6*701997 ≤ (2*j+1)*114 + b*(15-9) := funds 15
  omega

/-- The two active pairs bound the offset from opposite sides. -/
theorem rank8 (funds : funded T8.cfg j b) (phase : h%3=1)
    (test : fitsMask T8.cfg j h r) : 948168 ≤ r := by
  have := reach8 funds
  have x : 17088*r*38+2848*h*21+8544*j*19 < (9*8*r+3*h)*9033 :=
    test 19 2 (by decide) (by decide)
  have y : 17088*r*232+2848*h*37+8544*j*29 < (9*8*r+3*h)*55065 :=
    test 29 8 (by decide) (by decide)
  omega

/-- Here the active pair meets the minimum admissible offset. -/
theorem rank9 (funds : funded T9.cfg j b) (shift : 3*(j+26)<h)
    (test : fitsMask T9.cfg j h r) : 12633107 ≤ r := by
  have := reach9 funds
  have x : 17088*r*58+2848*h*31+8544*j*29 < (9*9*r+3*h)*12249 :=
    test 29 2 (by decide) (by decide)
  omega

end Limits
end E612.Odd.Joint
