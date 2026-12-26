import OddGully
import Odd.GullyWords

/-! The word format is sufficient on every remaining interval, independently
of the word size used in the separately evaluated 196–198 certificate. -/
namespace E612.Odd.Gully

theorem coded_pending :
    Pending ↔
      (∀ {r t}, individual r t → Rim.Evidence r t) ∧
      (∀ v ∈ Cross.Strip.intervals, 199 ≤ v.1 → v.1 ≤ 455 →
        ∃ G, Cross.Strip.Slab.Gully.Coded v.1 v.2 G) := by
  have ordered : ∀ v ∈ Cross.Strip.intervals, v.1 ≤ v.2 := by
    have e : Cross.Strip.intervals.all (fun v => decide (v.1≤v.2)) = true := by decide +kernel
    exact fun v h => of_decide_eq_true (List.all_eq_true.mp e v h)
  constructor
  · intro c
    refine ⟨c.c11,?_⟩
    intro v hv l h
    obtain ⟨G,g⟩ := c.grid v hv l h
    exact ⟨G,(Cross.Strip.Slab.Gully.coded_iff (by omega) (ordered v hv)).mp g⟩
  rintro ⟨c,r⟩
  refine ⟨c,?_⟩
  intro v hv l h
  obtain ⟨G,g⟩ := r v hv l h
  exact ⟨G,(Cross.Strip.Slab.Gully.coded_iff (by omega) (ordered v hv)).mpr g⟩

theorem formula_of_words {r t d : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1))
    (small : ∀ {i j}, individual i j → Rim.Evidence i j)
    (plans : ∀ v ∈ Cross.Strip.intervals, 199 ≤ v.1 → v.1 ≤ 455 →
      ∃ G, Cross.Strip.Slab.Gully.Coded v.1 v.2 G) :
    Eventual r d ↔ Progress.rule r t :=
  conditional_eventual hr ht hd (coded_pending.mpr ⟨small,plans⟩)

end E612.Odd.Gully
