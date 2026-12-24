import Odd.Strip
import Odd.RampSound
import Odd.RampTable
import Odd.PathSound
import Odd.PathCodeTable

namespace E612.Odd.Strip

theorem marked_false {r t : ℕ} (hr : 13 ≤ r) (hr' : r < 1024) (ht : 10 ≤ t)
    (ht' : t < 419) (h : marked r t = true) : ¬Claim r (t*(3*r-1)) := by
  simp only [marked,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  rcases h with (e|e)|⟨b,e⟩
  · obtain ⟨z,hz⟩ := Ramp.full r hr hr' t ht ht' e
    exact Ramp.sound hz
  · obtain ⟨z,hz⟩ := PathCode.full r hr hr' t ht ht' e
    exact PathCode.sound hz
  · obtain ⟨z,hz⟩ := Short.full r hr (by omega) t ht ht' e
    exact PathCode.sound hz

theorem outside {r t : ℕ} (hr : 13 ≤ r) (ht : 10 ≤ t) (e : ¬hole r t) :
    ¬Claim r (t*(3*r-1)) := by
  by_cases hi : 419 ≤ t
  · exact uniform_false (by omega) hi
  by_cases he : Stroke.threshold t ≤ r
  · exact Stroke.threshold_false (by omega) ht (by omega) he
  have h := allColumns t ht (by omega)
  unfold column at h
  have z := atIndex (i:=r-13) h (by omega)
  rw [Nat.sub_add_cancel hr] at z
  simp only [known,Bool.or_eq_true,decide_eq_true_eq] at z
  rcases z with ((m|u)|v)|x
  · have := (Stroke.threshold_le t).trans (Stroke.frontier_le ht (by omega))
    exact marked_false hr (by omega) ht (by omega) m
  · exact high_false (by omega) u
  · exact test_false (by omega) (by omega) v
  exact (e x).elim

theorem high_false_from_fourteen {r t : ℕ} (hr : 13 ≤ r) (ht : 14 ≤ t) :
    ¬Claim r (t*(3*r-1)) :=
  outside hr (by omega) (by unfold hole; omega)

theorem rank_false_from_53 {r t : ℕ} (hr : 53 ≤ r) (ht : 10 ≤ t) :
    ¬Claim r (t*(3*r-1)) :=
  outside (by omega) ht (by unfold hole; omega)

end E612.Odd.Strip
