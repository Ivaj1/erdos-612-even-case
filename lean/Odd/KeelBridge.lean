import Odd.RimeSound
import Odd.Eventual
import Odd.KeelCode

/-! Reuse the original graph theorems. The kernel checks definitional
equality of the entire page, slope and transition predicates. -/
namespace E612.Odd.Keel
open E612.Odd.Cross.Strip.Slab.Gully.Tile
set_option maxHeartbeats 5000000

def Stream.toWide (s : Stream) : Wide.Stream := ⟨s.piece⟩

variable {s : Stream} {a b r d : ℕ}

theorem upper (ha : 193 ≤ a) (hb : b ≤ 458)
    (e : grid b = true) (p : pages s a b = true) (g : Sharp s a b) (c : Full s a b)
    (l : a ≤ r) (h : r ≤ b) (hd : d=9*(3*r-1)) : Claim r d := by
  have u : Wide.Good s.toWide a b := ⟨Wide.remaining ha (l.trans h) hb,e,p⟩
  exact (Wide.plan u g c).claim ha l h hd

theorem central (ha : 81 ≤ a) (hb : b ≤ 192) (hdiff : b ≤ a+2)
    (e : grid b = true) (p : pages s a b = true) (g : Sharp s a b) (c : Full9 s a b)
    (l : a ≤ r) (h : r ≤ b) (hd : d=9*(3*r-1)) : Claim r d := by
  have u : Wide.North.Good9 s.toWide a b := ⟨⟨ha,l.trans h,hb,hdiff⟩,e,p⟩
  exact Wide.North.claim9 u g c l h hd
end E612.Odd.Keel
