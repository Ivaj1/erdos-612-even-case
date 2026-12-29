import NineSeven
import MidChain
namespace E612.Nine
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

open Seams Mixed Loop

theorem scaling (hr : (100000:Rat)≤a) (hd : 0≤d) (hu : d≤14*a)
    (g : 0<h) (j : h≤(b+270)/19-(a+9)/4000) :
    d≤a*(b-30)/12 ∧ 4*(d+(3*a-1)*h)≤a*(b-30) := by
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤b-198 by grind)
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤a-100000 by grind)
  have := Rat.mul_le_mul_of_nonneg_left j (show 0≤a by grind)
  grind

def cash (r x L : Int) (h : Rat) : Rat :=
  4*(min ((x:Rat)-L) (((r:Rat)*↑(max 0 (room2 r x L-30)))/12)+(3*(r:Rat)-1)*h-((x:Rat)-L))

theorem safe (hr : 100000≤r) (hl : 1≤L) (ord : L≤x) (s : full r x L)
    (g : 0≤h) (j : 0<h → h≤((room2 r x L:Rat)+270)/19-((r:Rat)+9)/4000) :
    cash r x L h≤(arm r x L:Rat) ∧ -cash r x L h≤(arm r L x:Rat) := by
  have he : room2 r x L=room2 r L x := by unfold room2;omega
  have m:=Int.mul_nonneg (show 0≤r by omega) (show 0≤max 0 (room2 r x L-30) by omega)
  have e := Rat.intCast_nonneg.mpr m
  have a := Rat.intCast_le_intCast.mpr (show r*max 0 (room2 r x L-30)≤reserve r x L by unfold reserve;omega)
  have b := Rat.intCast_le_intCast.mpr (show 0≤reserve r L x by unfold reserve;rw [←he];omega)
  have t : 100000≤(r:Rat) := by have := Rat.intCast_le_intCast.mpr hr;grind
  have f := Rat.intCast_le_intCast.mpr ord
  have v : (x:Rat)-L≤14*(r:Rat) := by
    have := Rat.intCast_le_intCast.mpr (show x-L≤14*r by unfold full at s;omega)
    grind
  unfold cash arm
  by_cases p0 : 0<h
  · have p1 := scaling t (by grind : 0≤(x:Rat)-L) v p0 (j p0)
    have k : 30≤room2 r x L := Rat.intCast_le_intCast.mp (by have := j p0;grind)
    rw [show max 0 (room2 r x L-30)=room2 r x L-30 by omega] at a e ⊢
    have := Rat.mul_nonneg (show 0≤3*(r:Rat)-1 by grind) g
    simp only [Rat.min_def]
    grind
  have l : h=0 := by grind
  rw [l]
  simp only [Rat.min_def]
  grind

abbrev Price := Int → Int → Rat
def computed (r : Int) (P : Price) : Prop :=
  (∀ a b, P b a= -P a b) ∧ ∀ {x L : Int}, 1≤L → L≤x → full r x L →
    ∃ h : Rat, 0≤h ∧ (0<h → h≤((room2 r x L:Rat)+270)/19-((r:Rat)+9)/4000) ∧ P x L=cash r x L h

theorem bank {P : Price} (hr : 100000≤r) (l : computed r P) (hx : 1≤x) (hl : 1≤L) (s : full r x L) :
    P x L≤(arm r x L:Rat) ∧ -P x L≤(arm r L x:Rat) := by
  by_cases ord : L≤x
  · obtain ⟨h,g,j,e⟩:=l.2 hl ord s
    rw [e];exact safe hr hl ord s g j
  have ord' : x≤L := by omega
  have s' : full r L x := by unfold full at *;omega
  obtain ⟨h,g,j,e⟩:=l.2 hx ord' s'
  have := safe hr hx ord' s' g j
  rw [l.1 L x,e];grind
end E612.Nine
