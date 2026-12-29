import ReachLimits
import MidChain
namespace E612.Reach
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

open Seams Mixed Loop



def Bound (r b d h : Rat) :=
  h ≤ (b+50)/19-77*(r+1)/5000 ∧ (b≤r → h ≤ (b+50)/22-77*(r+1)/5000 ∧
     (12*r+9<d → h ≤ (b+39)/22-77*(r+1)/5000))

theorem chosen (s : full r x L) (h : 12*r+9<x-L) :
    room2 r x L=27*r-9-2*x-L ∨ r<0 := by unfold room2 full at *;omega

theorem scaling (hr : (500:Rat)≤a) (hu : 2*d≤27*a) (t : Bound a b d h)
    (jn : 0≤j) (jb : b-30≤j) :
    4*(d+(3*a-1)*h)≤a*j := by
  have := Rat.mul_nonneg (show 0≤a by grind) jn
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤a-500 by grind)
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤j-(b-30) by grind)
  by_cases p : b≤a
  · have small : (3*a-1)*h≤(3*a-1)*((j+80)/22-77*(a+1)/5000) :=
      Rat.mul_le_mul_of_nonneg_left (by have:=(t.2 p).1;grind) (by grind)
    by_cases v : d≤12*a+9
    · grind
    have big : (3*a-1)*h≤(3*a-1)*((j+69)/22-77*(a+1)/5000) :=
      Rat.mul_le_mul_of_nonneg_left (by have:=(t.2 p).2 (by grind);grind) (by grind)
    grind
  have := Rat.mul_le_mul_of_nonneg_left t.1 (show 0≤3*a-1 by grind)
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤b-a by grind)
  grind

def cash (r x L : Int) (h : Rat) : Rat :=
  4*max (min 0 (((r:Rat)*↑(max 0 (room2 r x L-30)))/11-((x:Rat)-L))) ((3*(r:Rat)-1)*h)

theorem safe (hr : 500≤r) (hl : 1≤L) (ord : L≤x) (s : full r x L)
    (j : Bound r (room2 r x L) ((x:Rat)-L) h) :
    cash r x L h≤(arm r x L:Rat) ∧ -cash r x L h≤(arm r L x:Rat) := by
  have he : room2 r x L=room2 r L x := by unfold room2;omega
  have m:=Int.mul_nonneg (show 0≤r by omega) (show 0≤max 0 (room2 r x L-30) by omega)
  have e := Rat.intCast_nonneg.mpr m
  have a := Rat.intCast_le_intCast.mpr (show r*max 0 (room2 r x L-30)≤reserve r x L by unfold reserve;omega)
  have b := Rat.intCast_le_intCast.mpr (show 0≤reserve r L x by unfold reserve;rw [←he];omega)
  have t : 500≤(r:Rat) := by have := Rat.intCast_le_intCast.mpr hr;grind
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
    ∃ h : Rat, Bound r (room2 r x L) ((x:Rat)-L) h ∧ P x L=cash r x L h

theorem bank {P : Price} (hr : 500≤r) (l : computed r P) (hx : 1≤x) (hl : 1≤L) (s : full r x L) :
    P x L≤(arm r x L:Rat) ∧ -P x L≤(arm r L x:Rat) := by
  by_cases ord : L≤x
  · obtain ⟨h,j,e⟩:=l.2 hl ord s
    rw [e];exact safe hr hl ord s j
  have ord' : x≤L := by omega
  have s' : full r L x := by unfold full at *;omega
  obtain ⟨h,j,e⟩:=l.2 hx ord' s'
  have := safe hr hx ord' s' j
  rw [l.1 L x,e];grind
end E612.Reach
