import OddSlab
import Odd.SlabPeaks

/-! The remaining 67 price certificates can all use the peak test.
No hypothesis about word sizes, ranks below 206, or the representation
of a price function is needed. The tests still have to be established. -/
namespace E612.Odd.Slab
open Cross.Strip
set_option maxHeartbeats 3200000

theorem scheduled :
    Pending ↔
      (∀ {r t}, individual r t → Rim.Evidence r t) ∧
      (∀ v ∈ intervals, 196 ≤ v.1 → v.1 ≤ 455 → ∃ G, Cross.Strip.Slab.Peaks v.1 v.2 G) := by
  have ordered : ∀ v ∈ intervals, v.1 ≤ v.2 := by
    have e : intervals.all (fun v => decide (v.1≤v.2)) = true := by decide +kernel
    exact fun v h => of_decide_eq_true (List.all_eq_true.mp e v h)
  constructor
  · intro c
    refine ⟨c.c11,?_⟩
    intro v hv l h
    obtain ⟨G,g⟩ := c.grid v hv l h
    exact ⟨G,(Cross.Strip.Slab.peaks_iff (by omega) (ordered v hv)).mp g⟩
  rintro ⟨c,r⟩
  refine ⟨c,?_⟩
  intro v hv l h
  obtain ⟨G,g⟩ := r v hv l h
  exact ⟨G,(Cross.Strip.Slab.peaks_iff (by omega) (ordered v hv)).mpr g⟩

theorem peak_formula {r t d : ℕ} (hr : 2≤r) (ht : 1≤t) (hd : d=t*(3*r-1))
    (small : ∀ {i j}, individual i j → Rim.Evidence i j)
    (peak : ∀ v ∈ intervals, 196 ≤ v.1 → v.1 ≤ 455 → ∃ G, Cross.Strip.Slab.Peaks v.1 v.2 G) :
    Eventual r d ↔ Progress.rule r t :=
  conditional_eventual hr ht hd (scheduled.mpr ⟨small,peak⟩)

end E612.Odd.Slab
