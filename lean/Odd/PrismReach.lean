import Odd.ReservePlans
import Odd.LinkIntervals

/-! Reuse only the certified height surfaces. The reserve and label
arrays must still satisfy Valid. These two implications expose that premise. -/
namespace E612.Odd.Prism.Reach
open Hex (Plan Safe)
open Link (Codes)
open Reserve (Valid)
set_option maxHeartbeats 18000000

def eight : Plan := ⟨Joint.T8.cfg,46,226,15180,103383041534741280⟩
def nine : Plan := ⟨Joint.T9.cfg,340,1099,133482,528741535285558848⟩

theorem safe8 : Safe eight := by decide +kernel
theorem safe9 : Safe nine := by decide +kernel
theorem paid8 : Link.Funded eight := by decide +kernel
theorem paid9 : Link.Funded nine := by decide +kernel

theorem from8 {r : ℕ} {A R : Codes} (ok : Valid eight Link.base8 A R) (hr : 15180 ≤ r) :
    Claim r (8*(3*r-1)) := Reserve.graph safe8 paid8 ok hr
theorem from9 {r : ℕ} {A R : Codes} (ok : Valid nine Link.base9 A R) (hr : 133482 ≤ r) :
    Claim r (9*(3*r-1)) := Reserve.graph safe9 paid9 ok hr

/-- With the fixed 8-mask and at least this reach, even a different
offset cannot improve the threshold. Use row width and the pair (1,3). -/
theorem optimal8 {ρ : Plan} (hp : Safe ρ) (hs : ρ.s = Joint.T8.cfg)
    (hj : eight.reach ≤ ρ.reach) : eight.rank ≤ ρ.rank := by
  have row := hp.2.2.1
  have pair := (hp.2.2.2.2.1 ⟨1,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide)).2
  rw [hs] at pair row
  change 17088*ρ.rank*3 + 2848*ρ.offset*4 + 8544*ρ.reach*3 <
    (72*ρ.rank+3*ρ.offset)*715 at pair
  change 8544*(2*ρ.reach+36) < 72*ρ.rank+3*ρ.offset at row
  dsimp [eight] at hj ⊢
  omega

/-- The first excluded multiple for (2,4) gives the optimal rank
for this 9-mask, independently of the bias and offset. -/
theorem fixed9 {ρ : Plan} (hp : Safe ρ) (hs : ρ.s = Joint.T9.cfg) :
    70230*ρ.reach+949422 < 186*ρ.rank := by
  have pair := (hp.2.2.2.2.1 ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide)).2
  have off := hp.2.2.2.2.2.1
  rw [hs] at pair off
  change 17088*ρ.rank*8 + 2848*ρ.offset*6 + 8544*ρ.reach*4 <
    (81*ρ.rank+3*ρ.offset)*1690 at pair
  change 3*(ρ.reach+26) < ρ.offset at off
  omega

theorem optimal9 {ρ : Plan} (hp : Safe ρ) (hs : ρ.s = Joint.T9.cfg)
    (hj : nine.reach ≤ ρ.reach) : nine.rank ≤ ρ.rank := by
  have := fixed9 hp hs
  dsimp [nine] at hj ⊢
  omega

end E612.Odd.Prism.Reach
