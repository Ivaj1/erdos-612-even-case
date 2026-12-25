import Odd.Bands
import Odd.RibbonTable
import Odd.Exceptional13
import Odd.Exceptional14
import Odd.Exceptional15

/-! The last high multipliers. At ranks at least thirteen precisely three
pairs with t at least ten satisfy the conjectured bound. -/
namespace E612.Odd.Progress

theorem upper {r t : ℕ} (hr : 13 ≤ r) (ht : 10 ≤ t) :
    Claim r (t*(3*r-1)) ↔ (r ≤ 15 ∧ t = 11) := by
  constructor
  · intro h
    by_contra e
    by_cases gap : Strip.hole r t
    · exact Ribbon.close hr gap e h
    exact Strip.outside hr ht gap h
  · rintro ⟨a,rfl⟩
    rcases (show r=13 ∨ r=14 ∨ r=15 by omega) with rfl|rfl|rfl
    · exact exceptional13
    · exact exceptional14
    · exact exceptional15

theorem upper_negative {r t : ℕ} (hr : 16 ≤ r) (ht : 10 ≤ t) :
    ¬Claim r (t*(3*r-1)) := fun h => by
  have := (upper (by omega) ht).mp h
  omega

theorem split_at_eleven {r : ℕ} (hr : 13 ≤ r) (hr' : r ≤ 15) :
    ¬Claim r (10*(3*r-1)) ∧ Claim r (11*(3*r-1)) ∧ ¬Claim r (12*(3*r-1)) := by
  rw [upper hr (by decide : 10 ≤ 10),upper hr (by decide : 10 ≤ 11),
    upper hr (by decide : 10 ≤ 12)]
  omega

end E612.Odd.Progress
