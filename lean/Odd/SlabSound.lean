import Odd.SlabSlope
import Odd.SlabMove
import Odd.SlabChunk
import Odd.AnchorScan

/-! The division into proof tasks is immaterial. A certificate for
every row covers every frontier used by the six-layer theorem. -/
namespace E612.Odd.Cross.Strip.Slab
open Fixed
set_option maxHeartbeats 4000000
variable {T : Board} {a b x z p q w : ℕ}

def Complete (T : Board) (a b : ℕ) : Prop :=
  ∀ q, 7 ≤ q → q ≤ 36 → Pass T a b q 0 11881

theorem covered (bounds : Bounds a b) (c : Complete T a b) (f : Front a b x z q p w) :
    entry T a b p q w = true := by
  have hp := f.pb
  have hw := f.wb
  have pp := (live f).1
  have pw := (live f).2.1
  let n := (p-1)*109+(w-1)
  have e := c q f.lo f.hi n (Nat.zero_le _) (by unfold n;omega)
  rw [show n/109+1=p by unfold n;omega,show n%109+1=w by unfold n;omega] at e
  rcases e with ⟨high,big⟩ | yes
  · have hb := bounds.low.trans bounds.ordered
    have := narrow f hb high
    have := narrow f.reverse hb high
    omega
  exact yes

theorem block (h : Good T a b) (c : Complete T a b) : Block a b (T.rate a b) where
  toSmooth := Board.smooth h
  size := Board.size h
  front := by
    intro x z q p w hx hz ql qh pos
    dsimp only
    intro pm wm pb wb sum ll rr
    have f : Front a b x z q p w := ⟨hx,hz,ql,qh,pos,pm,wm,pb,wb,sum,ll,rr⟩
    by_cases small : cheap a p q w
    · exact Scan.automatic (Board.smooth h) f small
    exact transfer h f (lower f h.low) (upper f h.low)
      (by unfold first;omega) (by unfold first;omega)
      (checked f h.toBounds (covered h.toBounds c f) small)

end E612.Odd.Cross.Strip.Slab
