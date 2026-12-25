import Odd.BandT6
import Odd.BandT7
import Odd.BandProof

namespace E612.Odd.Catalog
variable {r : ℕ}

theorem six (lo : 19 ≤ r) (hi : r ≤ 30) : Claim r (6*(3*r-1)) :=
  Table.Band.via_table (s:=30) checked30_6 lo hi rfl rfl rfl (by decide)
    (by omega) (by decide) hi (by omega)

theorem seven (lo : 19 ≤ r) (hi : r ≤ 22) : Claim r (7*(3*r-1)) :=
  Table.Band.via_table (s:=28) checked28_7 lo hi rfl rfl rfl (by decide)
    (by omega) (by decide) (by omega) (by omega)

end E612.Odd.Catalog
