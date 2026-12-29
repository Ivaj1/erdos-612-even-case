import WaveSeven
import MidChain
namespace E612.Wave
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

open Seams Mixed Loop


def Bound (r b h : Rat) :=
  h ≤ (b+134)/19-3*(r+4)/250 ∧ (b≤r → h ≤ (b+134)/22-3*(r+4)/250)

theorem scaling (hr : (1000:Rat)≤a) (hu : 2*d≤27*a) (t : Bound a b h)
    (jn : 0≤j) (jb : b-30≤j) :
    4*(d+(3*a-1)*h)≤a*j := by
  have := Rat.mul_nonneg (show 0≤a by grind) jn
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤a-1000 by grind)
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤j-(b-30) by grind)
  by_cases p : b≤a
  · have := Rat.mul_le_mul_of_nonneg_left (t.2 p) (show 0≤3*a-1 by grind)
    by_cases w : b≤30
    · have := Rat.mul_nonneg (show 0≤3*a-1 by grind) (show 0≤30-b by grind)
      grind
    have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤b-30 by grind)
    grind
  have := Rat.mul_le_mul_of_nonneg_left t.1 (show 0≤3*a-1 by grind)
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤b-a by grind)
  grind

def cash (r x L : Int) (h : Rat) : Rat :=
  4*max (min 0 (((r:Rat)*↑(max 0 (room2 r x L-30)))/11-((x:Rat)-L))) ((3*(r:Rat)-1)*h)

theorem safe (hr : 1000≤r) (hl : 1≤L) (ord : L≤x) (s : full r x L)
    (j : Bound r (room2 r x L) h) :
    cash r x L h≤(arm r x L:Rat) ∧ -cash r x L h≤(arm r L x:Rat) := by
  have he : room2 r x L=room2 r L x := by unfold room2;omega
  have m:=Int.mul_nonneg (show 0≤r by omega) (show 0≤max 0 (room2 r x L-30) by omega)
  have e := Rat.intCast_nonneg.mpr m
  have a := Rat.intCast_le_intCast.mpr (show r*max 0 (room2 r x L-30)≤reserve r x L by unfold reserve;omega)
  have b := Rat.intCast_le_intCast.mpr (show 0≤reserve r L x by unfold reserve;rw [←he];omega)
  have t : 1000≤(r:Rat) := by have := Rat.intCast_le_intCast.mpr hr;grind
  have f := Rat.intCast_le_intCast.mpr ord

  have v : 2*((x:Rat)-L)≤27*(r:Rat) := by
    have := Rat.intCast_le_intCast.mpr (show 2*(x-L)≤27*r by unfold full at s;omega)
    grind
  have j0:=Rat.intCast_nonneg.mpr (show 0≤max 0 (room2 r x L-30) by omega)
  have j1:=Rat.intCast_le_intCast.mpr (show room2 r x L-30≤max 0 (room2 r x L-30) by omega)
  have := scaling t v j j0 (by grind)
  unfold cash arm
  simp only [Rat.min_def,Rat.max_def]
  grind

abbrev Price := Int → Int → Rat
def computed (r : Int) (P : Price) : Prop :=
  (∀ a b, P b a= -P a b) ∧ ∀ {x L : Int}, 1≤L → L≤x → full r x L →
    ∃ h : Rat, Bound r (room2 r x L) h ∧ P x L=cash r x L h

theorem bank {P : Price} (hr : 1000≤r) (l : computed r P) (hx : 1≤x) (hl : 1≤L) (s : full r x L) :
    P x L≤(arm r x L:Rat) ∧ -P x L≤(arm r L x:Rat) := by
  by_cases ord : L≤x
  · obtain ⟨h,j,e⟩:=l.2 hl ord s
    rw [e];exact safe hr hl ord s j
  have ord' : x≤L := by omega
  have s' : full r L x := by unfold full at *;omega
  obtain ⟨h,j,e⟩:=l.2 hx ord' s'
  have := safe hr hx ord' s' j
  rw [l.1 L x,e];grind
end E612.Wave
