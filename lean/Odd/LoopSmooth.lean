import Odd.LoopDual

/-! The seven integer columns are the genuine directional derivatives of
the alternating family V, VU, VU², VU³, VW, VUW, VW² in centred coordinates. -/
namespace E612.Odd.Flux.Dual
set_option maxHeartbeats 3000000

noncomputable def line (x : Jet) (h : ℝ) := (x.v:ℝ)+(x.d:ℝ)*h

def Trace (x : Jet) (f : ℝ → ℝ) := f 0 = (x.v:ℝ) ∧ HasDerivAt f (x.d:ℝ) 0

theorem linear (x : Jet) : Trace x (line x) := by
  refine ⟨by simp [line],?_⟩
  have a := (((hasDerivAt_id' (0:ℝ)).const_mul (x.d:ℝ)).const_add (x.v:ℝ))
  rw [mul_one] at a
  exact a

variable {x y z : Jet} {f g k : ℝ → ℝ}

theorem Trace.add (a : Trace x f) (b : Trace y g) : Trace (x+y) (fun h => f h+g h) := by
  change f 0 + g 0 = ((x.v+y.v:ℤ):ℝ) ∧ HasDerivAt _ ((x.d+y.d:ℤ):ℝ) 0
  rw [Int.cast_add,Int.cast_add]
  exact ⟨congrArg₂ (·+·) a.1 b.1,a.2.fun_add b.2⟩

theorem Trace.sub (a : Trace x f) (b : Trace y g) : Trace (x-y) (fun h => f h-g h) := by
  change f 0 - g 0 = ((x.v-y.v:ℤ):ℝ) ∧ HasDerivAt _ ((x.d-y.d:ℤ):ℝ) 0
  rw [Int.cast_sub,Int.cast_sub]
  exact ⟨congrArg₂ (·-·) a.1 b.1,a.2.fun_sub b.2⟩

theorem Trace.mul (a : Trace x f) (b : Trace y g) : Trace (x*y) (fun h => f h*g h) := by
  change f 0 * g 0 = ((x.v*y.v:ℤ):ℝ) ∧ HasDerivAt _ ((x.d*y.v+x.v*y.d:ℤ):ℝ) 0
  push_cast
  refine ⟨congrArg₂ (·*·) a.1 b.1,?_⟩
  simpa only [a.1,b.1] using a.2.fun_mul b.2

theorem feature_trace (a : Trace x f) (b : Trace y g) (c : Trace z k) (j : Fin 7) :
    Trace (features x y z j) (fun h => features (f h) (g h) (k h) j) := by
  have V := ((a.sub b).mul (b.sub c)).mul (c.sub a)
  have U := ((a.mul a).add (b.mul b)).add (c.mul c)
  have W := (a.mul b).mul c
  fin_cases j
  · exact V
  · exact V.mul U
  · exact (V.mul U).mul U
  · exact ((V.mul U).mul U).mul U
  · exact V.mul W
  · exact (V.mul U).mul W
  · exact (V.mul W).mul W

noncomputable def potential (b : Fin 7 → ℝ) (x y z : ℝ) :=
  ∑ j, b j * features x y z j

noncomputable def path (b : Fin 7 → ℝ) (t : ℕ) (s : Sample) (h : ℝ) :=
  potential b (line (cx t s) h) (line (cy t s) h) (line (cz t s) h)

theorem derivative (b : Fin 7 → ℝ) (t : ℕ) (s : Sample) :
    HasDerivAt (path b t s) (∑ j, b j * (moment t s j:ℝ)) 0 := by
  unfold path potential
  apply HasDerivAt.fun_sum
  intro j _
  exact (feature_trace (linear _) (linear _) (linear _) j).2.const_mul _

/-- Failure of the aggregate frozen-triangle inequality, even allowing
arbitrary real coefficients and restricting to strict pair constraints. -/
theorem failure (t : ℕ) (ht : t=8 ∨ t=9) (b : Fin 7 → ℝ) :
    ∃ s, legal t s ∧ (balance t s:ℝ) + deriv (path b t s) 0 < 0 := by
  simp only [(derivative _ _ _).deriv]
  rcases ht with rfl | rfl
  · exact obstruction eight b
  · exact obstruction nine b

end E612.Odd.Flux.Dual
