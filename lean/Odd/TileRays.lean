import Odd.TileSamples

/-! Unconditional obstructions for the centred angular coordinate.
All restrictions are on families of potentials. -/
namespace E612.Odd.Sector.Taper
open Port
set_option maxHeartbeats 4000000

theorem no_linear8 (P : Family) (h : ∀ r, 46 ≤ r → r ≤ 85 → Port.Good 85 r 8 (P r))
    (c : ℝ) : ¬ Follows 85 8 46 P (fun n => n*c) := by
  intro e
  have m : model true (fun n => n*c) := by
    simp [model]
  have u := bound h e m upper8_ok
  have l := bound h e m lower8_ok
  norm_num at u l
  linarith

theorem centre9 (P : Family) (h : ∀ r, 42 ≤ r → r ≤ 192 → Port.Good 192 r 9 (P r))
    (f : ℕ → ℝ) (e : Follows 192 9 42 P f) : 150*f 1 ≤ 1 := by
  have c := centre h (by decide +kernel) (by decide +kernel)
  have i : 0 ≤ signed 192 9 (up 192 9) (dn 192 9) := by decide +kernel
  have g : gap 192 9 (up 192 9) (dn 192 9) = 1 := by decide +kernel
  unfold mark at c
  rw [e 192 (by decide) (by decide) _ _ i,e 42 (by decide) (by decide) _ _ i,g] at c
  norm_num at c
  linarith

theorem no_taper9 (P : Family) (h : ∀ r, 42 ≤ r → r ≤ 192 → Port.Good 192 r 9 (P r))
    (f : ℕ → ℝ) (m : Shape f) : ¬ Follows 192 9 42 P f := by
  intro e
  have u := centre9 P h f e
  have l := bound h e (show model false f from m) lower9_ok
  norm_num at l
  linarith

theorem clipped {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) :
    Shape (fun n => min (n:ℝ) c * u) := by
  refine ⟨by simp [hc],?_⟩
  intro i j o
  have w : (i:ℝ) ≤ j := by exact_mod_cast o
  rw [← sub_mul,← mul_assoc]
  refine ⟨mul_nonneg (sub_nonneg.mpr (min_le_min_right c w)) hu,
    mul_le_mul_of_nonneg_right ?_ hu⟩
  rw [Nat.cast_one]
  rcases le_total 1 c with b|b
  · rw [min_eq_left b,mul_one]
    rcases le_total (i:ℝ) c with t|t
    · rw [min_eq_left t];linarith only [min_le_left (j:ℝ) c]
    rw [min_eq_right t,min_eq_right (t.trans w)];linarith
  rw [min_eq_right b]
  rcases eq_or_ne i j with e|e
  · simp [e]
  have k : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1≤j by omega)
  have v := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ j-i by linarith) hc
  linarith only [v,min_le_right (j:ℝ) c,le_min (Nat.cast_nonneg i) hc]

theorem no_clip9 (P : Family) (h : ∀ r, 42 ≤ r → r ≤ 192 → Port.Good 192 r 9 (P r))
    {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) :
    ¬ Follows 192 9 42 P (fun n => min (n:ℝ) c * u) :=
  no_taper9 P h _ (clipped hu hc)

end E612.Odd.Sector.Taper
