import OddFurther
import Odd.MeshSmall13
import Odd.MeshSmall14
import Odd.MeshSmall15
import Odd.WindowT6Table
import Odd.PackedT7Table
import Odd.StillT8Table
import Odd.AdaptiveBridge
import Odd.AdaptiveTable

/-! Further uniform positive ranges in EPPT (ii).
The cutoffs are sufficient for our certificates. No monotonicity of the
truth value in the rank or in the multiplier is assumed. -/
namespace E612.Odd

theorem sixth {r : ℕ} (hr : 380 ≤ r) : Claim r (6*(3*r-1)) :=
  WindowT6.tail hr

theorem seventh {r : ℕ} (hr : 3262 ≤ r) : Claim r (7*(3*r-1)) :=
  PackedT7.tail hr

theorem eighth {r : ℕ} (hr : 22746249319417 ≤ r) : Claim r (8*(3*r-1)) :=
  StillT8.tail hr

theorem ninth {r : ℕ} (hr : 553313207425537 ≤ r) : Claim r (9*(3*r-1)) :=
  Adaptive.verified_claim Adaptive.anchored Adaptive.allRows hr

theorem first_six {r t : ℕ} (hr : 507 ≤ r) (ht : 0 < t) (top : t ≤ 6) :
    Claim r (t*(3*r-1)) := by
  by_cases he : t = 6
  · subst t; exact sixth (by omega)
  exact first_five (by omega) ht (by omega)

theorem first_seven {r t : ℕ} (hr : 3262 ≤ r) (ht : 0 < t) (top : t ≤ 7) :
    Claim r (t*(3*r-1)) := by
  by_cases he : t = 7
  · subst t; exact seventh hr
  exact first_six (by omega) ht (by omega)

theorem first_eight {r t : ℕ} (hr : 22746249319417 ≤ r) (ht : 0 < t) (top : t ≤ 8) :
    Claim r (t*(3*r-1)) := by
  by_cases he : t = 8
  · subst t; exact eighth hr
  exact first_seven (by omega) ht (by omega)

theorem first_nine {r t : ℕ} (hr : 553313207425537 ≤ r) (ht : 0 < t) (top : t ≤ 9) :
    Claim r (t*(3*r-1)) := by
  by_cases he : t = 9
  · subst t; exact ninth hr
  exact first_eight (by omega) ht (by omega)

theorem through_fifteen {r t : ℕ} (hr : 13 ≤ r) (hu : r ≤ 15) (ht : 0 < t) (hv : t ≤ 9) :
    Claim r (t*(3*r-1)) := by
  by_cases lo : t ≤ 3
  · exact first_three (by omega) ht lo
  have ht4 : 4 ≤ t := by omega
  interval_cases r <;> interval_cases t
  · exact mesh13_4
  · exact mesh13_5
  · exact mesh13_6
  · exact mesh13_7
  · exact mesh13_8
  · exact mesh13_9
  · exact mesh14_4
  · exact mesh14_5
  · exact mesh14_6
  · exact mesh14_7
  · exact mesh14_8
  · exact mesh14_9
  · exact mesh15_4
  · exact mesh15_5
  · exact mesh15_6
  · exact mesh15_7
  · exact mesh15_8
  · exact mesh15_9

namespace Ranges

def extra (r t : ℕ) : Prop :=
  (13 ≤ r ∧ r ≤ 15 ∧ 4 ≤ t ∧ t ≤ 9) ∨ (380 ≤ r ∧ t = 6) ∨ (3262 ≤ r ∧ t = 7) ∨
    (22746249319417 ≤ r ∧ t = 8) ∨ (553313207425537 ≤ r ∧ t = 9)
instance (r t : ℕ) : Decidable (extra r t) := by unfold extra; infer_instance

theorem extra_true {r t : ℕ} (h : extra r t) : Claim r (t*(3*r-1)) := by
  rcases h with ⟨hl,hu,ht,hv⟩|⟨hr,rfl⟩|⟨hr,rfl⟩|⟨hr,rfl⟩|⟨hr,rfl⟩
  · exact through_fifteen hl hu (by omega) hv
  · exact sixth hr
  · exact seventh hr
  · exact eighth hr
  · exact ninth hr

def pending (r : ℕ) := (residual r).filter fun t => decide (¬ extra r t)

theorem mem_pending {r t : ℕ} : t ∈ pending r ↔ t ∈ residual r ∧ ¬ extra r t := by
  rw [pending,List.mem_filter,decide_eq_true_eq]

theorem low_pending {r t : ℕ} (hu : t ≤ 9) :
    t ∈ pending r ↔ 16 ≤ r ∧
      ((t = 4 ∧ r < 64) ∨ (t = 5 ∧ r < 507) ∨ (t = 6 ∧ r < 380) ∨
       (t = 7 ∧ r < 3262) ∨ (t = 8 ∧ r < 22746249319417) ∨ (t = 9 ∧ r < 553313207425537)) := by
  rw [mem_pending]
  unfold extra
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨_,_,_,_⟩ := residual_bounds h
    omega
  · intro h
    exact ⟨small_residual (by omega) (by omega) hu (by omega),by omega⟩

theorem high_pending {r t : ℕ} (ht : 10 ≤ t) :
    t ∈ pending r ↔ t ∈ residual r := by
  rw [mem_pending]
  unfold extra
  exact and_iff_left (by omega)

theorem medium_pending {r t : ℕ} (hr : 384 ≤ r) :
    t ∈ pending r ↔ (t = 5 ∧ r < 507) ∨
    (t = 7 ∧ r < 3262) ∨ (t = 8 ∧ r < 22746249319417) ∨
    (t = 9 ∧ r < 553313207425537) ∨
    ((t = 10 ∨ t = 11 ∨ t = 13) ∧ r < 1024) := by
  rw [mem_pending,medium_residual hr]
  unfold extra
  omega

theorem large_pending {r t : ℕ} (hr : 22746249319417 ≤ r) :
    t ∈ pending r ↔ t = 9 ∧ r < 553313207425537 := by
  rw [medium_pending (by omega)]
  omega

theorem large_range {r t : ℕ} (hr : 22746249319417 ≤ r) (ht : 0 < t) :
    (t ≤ 8 → Claim r (t*(3*r-1))) ∧ (Claim r (t*(3*r-1)) → t ≤ 9) :=
  ⟨first_eight hr ht, (large_true_range (by omega : 1024 ≤ r) ht).2⟩

theorem large_except_nine {r t : ℕ} (hr : 22746249319417 ≤ r) (ht : 0 < t) (hne : t ≠ 9) :
    Claim r (t*(3*r-1)) ↔ t ≤ 8 :=
  ⟨fun h => by have := (large_range hr ht).2 h; omega,first_eight hr ht⟩

theorem large_iff {r t : ℕ} (hr : 553313207425537 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ t ≤ 9 :=
  ⟨(large_range (by omega : 22746249319417 ≤ r) ht).2,first_nine hr ht⟩

theorem large_degree {r d : ℕ} (hr : 553313207425537 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    Claim r d ↔ d ≤ 9*(3*r-1) := by
  obtain ⟨t,rfl⟩ := hm
  have ht : 0 < t := by by_contra! h; rw [show t=0 by omega,mul_zero] at hd; omega
  rw [mul_comm (3*r-1) t,large_iff hr ht,mul_le_mul_iff_left₀ (show 0 < 3*r-1 by omega)]

/-- Classification for all sufficiently large ranks, stated for graphs. -/
theorem large_asymptotic {r d : ℕ} (hr : 553313207425537 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    (∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔ d ≤ 9*(3*r-1) :=
  (eventual_iff (r:=r) (d:=d) (by omega)).trans (large_degree hr hd hm)

theorem pending_bounds {r t : ℕ} (h : t ∈ pending r) :
    13 ≤ r ∧ r < 553313207425537 ∧ 4 ≤ t ∧ t ≤ 418 := by
  have b := residual_bounds (mem_pending.mp h).1
  by_cases hr : 22746249319417 ≤ r
  · have := (large_pending hr).mp h
    omega
  omega

theorem finite_pending : {p : ℕ × ℕ | p.2 ∈ pending p.1}.Finite := by
  apply ((Set.finite_Icc (13:ℕ) 553313207425536).prod (Set.finite_Icc (4:ℕ) 418)).subset
  intro p h
  have := pending_bounds (show p.2 ∈ pending p.1 from h)
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

/-- This interface never enters the remaining finite searches. -/
def verdict (r t : ℕ) : Option Bool := if extra r t then some true else report r t

theorem verdict_none {r t : ℕ} : verdict r t = none ↔ t ∈ pending r := by
  rw [mem_pending,← report_none]
  by_cases h : extra r t <;> simp [verdict,h]

theorem verdict_some {r t : ℕ} {b : Bool} (hr : 2 ≤ r) (ht : 0 < t)
    (hb : verdict r t = some b) : Claim r (t*(3*r-1)) ↔ b = true := by
  unfold verdict at hb
  split at hb
  next h => exact iff_of_true (extra_true h) (Option.some.inj hb).symm
  exact report_some hr ht hb

/-- The total decision function can be expensive on the remaining pairs. -/
def resolve (r t : ℕ) : Bool := if extra r t then true else improved r t

theorem uses_search {r t : ℕ} (h : t ∈ pending r) :
    resolve r t = Replace.evaluate r t := by
  obtain ⟨hh,h'⟩ := mem_pending.mp h
  rw [resolve,ite_eq_right h',reaches hh]

theorem same {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) : resolve r t = improved r t := by
  unfold resolve
  split
  next h => exact ((improved_iff hr ht).mp (extra_true h)).symm
  rfl

theorem resolve_iff {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ resolve r t = true := by
  rw [same hr ht,improved_iff hr ht]

private theorem quotient_pos {r d : ℕ} (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    0 < d/(3*r-1) := by
  have h := Nat.div_mul_cancel hm
  by_contra! h'
  rw [Nat.eq_zero_of_le_zero h',zero_mul] at h
  omega

theorem resolve_original {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔
    resolve r (d/(3*r-1)) = true := by
  rw [same hr (quotient_pos hd hm),improved_original hr hd hm]

theorem resolve_eventual {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    Eventual r d ↔ resolve r (d/(3*r-1)) = true := by
  rw [same hr (quotient_pos hd hm),improved_eventual hr hd hm]

theorem resolve_sharp {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    resolve r t = true ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = t*(3*r-1) →
        r*t*(G.diam+1) ≤ Fintype.card V := by
  rw [same hr ht,improved_sharp hr ht]

theorem explicit_sharp {r t : ℕ} (h : extra r t) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = t*(3*r-1) →
        r*t*(G.diam+1) ≤ Fintype.card V := by
  have hr : 2 ≤ r := by unfold extra at h; omega
  have ht : 0 < t := by unfold extra at h; omega
  exact (resolve_sharp hr ht).mp ((resolve_iff hr ht).mp (extra_true h))

end Ranges
end E612.Odd
