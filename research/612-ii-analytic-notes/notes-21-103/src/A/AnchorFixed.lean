import AnchorPad
namespace E612.Anchor
open Large Boxes Seat
set_option maxHeartbeats 4300000
set_option linter.unusedVariables false
variable {r t d n₀ e m u z x y p h j : Int} {f g : Boxes.Vec} {k n i : Nat} {X Y Z A B : Pt}


theorem physical (c : openArc r t h x u) :
    ∃ a : List Pt, a ≠ [] ∧ Scan r t (seat h) (door (t*(3*r-1)) h x) a
        (door (t*(3*r-1)) h x) (seat h) ∧
        (a.map Pt.a).sum - t*r*(a.length:Int) = u := by
  unfold openArc at c
  obtain ⟨a,b,f,e⟩ := c.realize
  have z := f.sum
  simp only [door,seat] at z
  exact ⟨a,b,f,by omega⟩

theorem anchorIff (s : Setup r t p h j) (a : 1≤x) (e : 2*x+(p-1)*(k:Int)=j)
    (b : j-x≤(2*r-h)*p) :
    Counter r t ↔ ∃ g, openArc r t h x g ∧ g<r*t-h-(p-t)*k := by
  have hp := s.hp; have hx := s.small
  have z := Int.mul_nonneg (show 0≤p-1 by omega) (show (0:Int)≤k by omega)
  have w : x≤2*(t*(3*r-1)) := by omega
  constructor
  · intro c;exact anyLoss s a w c _
  rintro ⟨g,f,l⟩
  have v := plain s a w rfl
  have i := bridge (n:=k) s v v (by simpa [door] using b) (by simpa [door] using b)
    (by simp only [door];omega)
  apply Failure.counter
  apply (Segment.join f i).closed
  have := s.len
  grind

def lastNine (r : Int) := ((27*r-9)%2).toNat
def startNine (r : Int) : Int := (27*r-9-13*(lastNine r : Int))/2

theorem nines (hr : 16≤r) :
    Counter r 9 ↔ ∃ g, openArc r 9 1 (startNine r) g ∧ g<9*r-1-5*(lastNine r : Int) := by
  have h := anchorIff (k:=lastNine r) (x:=startNine r) (nine hr)
    (by unfold startNine lastNine;omega)
    (by unfold startNine lastNine;omega)
    (by unfold startNine lastNine;omega)
  rw [Int.mul_comm r 9] at h
  exact h

theorem tens (hr : 10≤r) :
    Counter r 10 ↔ ∃ g, openArc r 10 5 (15*r-7) g ∧ g<10*r-5 := by
  have h := anchorIff (k:=0) (x:=15*r-7) (ten hr) (by omega) (by simp;omega) (by omega)
  rw [Int.mul_comm r 10,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at h
  exact h

theorem twelve :
    Counter 12 10 ↔ ∃ g, openArc 12 10 5 173 g ∧ g<115 :=
  tens (r:=12) (by decide)
end E612.Anchor
