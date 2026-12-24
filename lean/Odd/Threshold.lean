import Odd.Large
import Odd.Tail

/-! The two constructions overlap. In particular there is an absolute,
rank-independent cutoff beyond which all the odd cases with r ≥ 3 fail. -/
namespace E612.Odd
open Arc
variable {r t : ℕ}

theorem wider (hr : 39 ≤ r) (ht : 3*(2*r-1) ≤ t) :
    ¬Claim r (t*(3*r-1)) := by
  have ht' : 0 < t := by omega
  apply where_valid (g:=9) (by omega) ht' (by omega)
  intro d τ b a s
  obtain ⟨ha,hb,h₀⟩ := flank (r:=r) (by omega) ht'
  change 3*t*τ+t < (2*b+2)*τ at h₀
  change 3*τ ≤ t at ht
  have h₁ : 3*t+3 < 2*b+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=τ)
    nlinarith only [ht,h₀]
  change b ≤ a at ha
  change a ≤ b+1 at hb
  have h₂ : s = t+τ := rfl
  refine ⟨by omega,by omega,?_⟩
  have h₃ := Nat.mul_le_mul_left (2*r-9) (show 5*t ≤ 3*(a+b-s) by omega)
  have h₄ := Nat.mul_le_mul_left t (show 3*(3*r-1) ≤ 5*(2*r-9)+3 by omega)
  apply Nat.sub_le_iff_le_add.mpr
  unfold d
  nlinarith only [h₃,h₄,h₂,Nat.zero_le τ]

theorem broad (hr : 110 ≤ r) (ht : 5*(2*r-1) ≤ 2*t) :
    ¬Claim r (t*(3*r-1)) := by
  have ht' : 0 < t := by omega
  apply where_valid (g:=15) (by omega) ht' (by omega)
  intro d τ b a s
  obtain ⟨ha,hb,h₀⟩ := flank (r:=r) (by omega) ht'
  change 3*t*τ+t < (2*b+2)*τ at h₀
  change 5*τ ≤ 2*t at ht
  have h₁ : 3*t+2 < 2*b+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=τ)
    nlinarith only [show 2*τ ≤ t by omega,h₀]
  change b ≤ a at ha
  change a ≤ b+1 at hb
  have h₂ : s = t+τ := rfl
  refine ⟨by omega,by omega,?_⟩
  have h₃ := Nat.mul_le_mul_left (2*r-15) (show 8*t ≤ 5*(a+b-s) by omega)
  have h₄ := Nat.mul_le_mul_left t (show 5*(3*r-1) ≤ 8*(2*r-15)+5 by omega)
  apply Nat.sub_le_iff_le_add.mpr
  unfold d
  nlinarith only [h₃,h₄,h₂,Nat.zero_le τ]

theorem very_large (hr : 198 ≤ r) (ht : 900 ≤ t) : ¬Claim r (t*(3*r-1)) := by
  apply Uniform.tail (by omega) (by omega)
  have hp := Nat.mul_le_mul_left (r/18-11) ht
  have he := congrArg (fun x => x*t) (Nat.sub_add_cancel (show 11 ≤ r/18 by omega))
  rw [Nat.mul_comm _ 900] at hp
  rw [Nat.add_mul] at he
  rw [Nat.mul_assoc]
  omega

theorem rank_independent (hr : 4 ≤ r) (ht : 983 ≤ t) : ¬Claim r (t*(3*r-1)) := by
  by_cases e : 198 ≤ r
  · exact very_large e (by omega)
  by_cases b : 110 ≤ r
  · exact broad b (by omega)
  by_cases w : 39 ≤ r
  · exact wider w (by omega)
  by_cases f : 6 ≤ r
  · exact Arc.four f (by omega)
  interval_cases r <;> exact Arc.three (by decide) (by norm_num; omega)

end E612.Odd
