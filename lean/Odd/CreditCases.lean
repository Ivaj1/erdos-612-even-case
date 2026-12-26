import Odd.CreditProof
import Odd.CreditR31T6
import Odd.CreditR23T7
import Odd.CreditR19T8
import Odd.CreditR20T8
import Odd.CreditR21T8
import Odd.CreditR22T8
import Odd.CreditR23T8
import Odd.CreditR19T9
import Odd.CreditR20T9
import Odd.CreditR21T9
import Odd.CreditR22T9
import Odd.CreditR23T9


namespace E612.Odd.Table.Credit
set_option maxHeartbeats 900000

theorem case_31_6 : Claim 31 (6*(3*31-1)) :=
  graph checked31_6 (by decide) (by decide) rfl rfl rfl

theorem case_23_7 : Claim 23 (7*(3*23-1)) :=
  graph checked23_7 (by decide) (by decide) rfl rfl rfl

theorem case_19_8 : Claim 19 (8*(3*19-1)) :=
  graph checked19_8 (by decide) (by decide) rfl rfl rfl

theorem case_20_8 : Claim 20 (8*(3*20-1)) :=
  graph checked20_8 (by decide) (by decide) rfl rfl rfl

theorem case_21_8 : Claim 21 (8*(3*21-1)) :=
  graph checked21_8 (by decide) (by decide) rfl rfl rfl

theorem case_22_8 : Claim 22 (8*(3*22-1)) :=
  graph checked22_8 (by decide) (by decide) rfl rfl rfl

theorem case_23_8 : Claim 23 (8*(3*23-1)) :=
  graph checked23_8 (by decide) (by decide) rfl rfl rfl

theorem cases_8 {r : ℕ} (lo : 19 ≤ r) (hi : r ≤ 23) : Claim r (8*(3*r-1)) := by
  interval_cases r
  · exact case_19_8
  · exact case_20_8
  · exact case_21_8
  · exact case_22_8
  · exact case_23_8

theorem case_19_9 : Claim 19 (9*(3*19-1)) :=
  graph checked19_9 (by decide) (by decide) rfl rfl rfl

theorem case_20_9 : Claim 20 (9*(3*20-1)) :=
  graph checked20_9 (by decide) (by decide) rfl rfl rfl

theorem case_21_9 : Claim 21 (9*(3*21-1)) :=
  graph checked21_9 (by decide) (by decide) rfl rfl rfl

theorem case_22_9 : Claim 22 (9*(3*22-1)) :=
  graph checked22_9 (by decide) (by decide) rfl rfl rfl

theorem case_23_9 : Claim 23 (9*(3*23-1)) :=
  graph checked23_9 (by decide) (by decide) rfl rfl rfl

theorem cases_9 {r : ℕ} (lo : 19 ≤ r) (hi : r ≤ 23) : Claim r (9*(3*r-1)) := by
  interval_cases r
  · exact case_19_9
  · exact case_20_9
  · exact case_21_9
  · exact case_22_9
  · exact case_23_9

end E612.Odd.Table.Credit
