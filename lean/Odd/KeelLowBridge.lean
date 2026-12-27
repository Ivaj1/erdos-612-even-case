import Odd.KeelTransfer
import Odd.KeelBridge

namespace E612.Odd.Keel
open E612.Odd.Cross.Strip.Slab.Gully.Tile
set_option maxHeartbeats 5000000

theorem bottom {s : Stream} {a d : ℕ} (l : 42≤a) (h : a≤80)
    (e : grid a = true) (p : Low.pages s a a = true)
    (g : Low.SharpR s a a) (f : Low.Full9R s a a)
    (hd : d=9*(3*a-1)) : Claim a d := by
  have u : Wide.KeelGrid.Good9 s.toWide a a :=
    ⟨⟨l,le_rfl,h,by omega,rfl⟩,e,p⟩
  exact Wide.KeelGrid.claim9R u g f le_rfl le_rfl hd

end E612.Odd.Keel
