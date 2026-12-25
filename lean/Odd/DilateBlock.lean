import Odd.DilateProof
import Odd.DilateS20T5
import Odd.DilateS39T5

namespace E612.Odd.Table.Dilate

theorem block {r : ℕ} (h : 18 ≤ r) (k : r < 40) : Claim r (5*(3*r-1)) := by
  by_cases b : r ≤ 20
  · exact via_table (s:=20) checked20_5 rfl rfl rfl (by decide +kernel)
      (by omega) (by decide) b (by omega)
  · exact via_table (s:=39) checked39_5 rfl rfl rfl (by decide +kernel)
      (by omega) (by decide) (by omega) (by omega)
end E612.Odd.Table.Dilate
