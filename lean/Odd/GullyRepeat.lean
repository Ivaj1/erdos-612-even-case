import Odd.GullyTrace
import Odd.GullyData
import Odd.GullyTile
/-! Six increments of the actual sample row. The central two source
increments and last two destination increments are identical, after
alignment. Use one cached record in both places. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
namespace Trace
set_option maxHeartbeats 20000000
set_option maxRecDepth 32768
set_option Elab.async false

def shift (f : ℕ → ℚ) (n i : ℕ) := f (n+i)
def pair (f : ℕ → ℚ) :=
  (single (f 1-f 0)).join (single (f 2-f 1))

theorem pairValid (f : ℕ → ℚ) : Valid f 2 (pair f) :=
  (step f).join (step (shift f 1))

def firstSix (f : ℕ → ℚ) :=
  (pair f).join ((pair (shift f 2)).join (pair (shift (shift f 2) 2)))
def nextSix (f g : ℕ → ℚ) :=
  (pair g).join ((pair (shift g 2)).join (pair (shift f 2)))

theorem shared (f g : ℕ → ℚ)
    (move : ∀ i, i<2 → shift f 2 (i+1)-shift f 2 i =
      shift (shift g 2) 2 (i+1)-shift (shift g 2) 2 i) :
    Valid f 6 (firstSix f) ∧ Valid g 6 (nextSix f g) := by
  have a := pairValid (shift f 2)
  have b := a.reuse (g:=shift (shift g 2) 2) move
  exact ⟨(pairValid f).join (a.join (pairValid (shift (shift f 2) 2))),
    (pairValid g).join ((pairValid (shift g 2)).join b)⟩

noncomputable def sf (i : ℕ) :=
  src (stream196.rate 196 198) 24 10 182 (2101+i) - slope 196 11*((2101+i:ℕ):ℚ)
noncomputable def df (i : ℕ) :=
  dst (stream196.rate 196 198) 2 10 182 (2101+i) - slope 196 11*((2101+i:ℕ):ℚ)

theorem sampleReuse :
    Valid sf 6 (firstSix sf) ∧ Valid df 6 (nextSix sf df) := by
  apply shared
  intro i e
  interval_cases i <;> decide +kernel

theorem sampleExtrema :
    196*(changeAt (stream196.rate 196 198) 24 10 2 2101 182+
      (nextSix sf df).high-(firstSix sf).low)=1742 := by decide +kernel

theorem sampleViaTrace :
    Tilt (stream196.rate 196 198) 24 10 2 182 2101 2107 (budget 196 24 10 2) (slope 196 11) := by
  apply (tilt_iff (G:=stream196.rate 196 198) (p:=24) (q:=10) (w:=2) (z:=182)
    (l:=2101) (h:=2107) (c:=slope 196 11) (by decide) sampleReuse.1 sampleReuse.2).mpr
  have cost : 196 * budget 196 24 10 2 = 1763 := by decide +kernel
  linarith only [cost,sampleExtrema]

end Trace
end E612.Odd.Cross.Strip.Slab.Gully
