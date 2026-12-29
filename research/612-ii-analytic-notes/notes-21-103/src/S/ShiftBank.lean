import ShiftSeven
import MidChain
namespace E612.Shift
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

open Seams Mixed Loop

theorem keep (hr : (4600:Rat)≤a) (g : 0<h) (u : b≤184 → h≤(b+134)/22-2*(a+4)/625) :
    184≤b := by
  by_cases e : b≤184
  · have := u e;grind
  grind

theorem scaling (hr : (4600:Rat)≤a) (hd : 0≤d) (hu : d≤14*a)
    (g : 0<h) (q : 184≤b) (j : h≤(b+134)/19-2*(a+4)/625) :
    d≤a*(b-30)/11 ∧ 4*(d+(3*a-1)*h)≤a*(b-30) := by
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤b-184 by grind)
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤a-4600 by grind)
  have := Rat.mul_le_mul_of_nonneg_left j (show 0≤a by grind)
  grind

def cash (r x L : Int) (h : Rat) : Rat :=
  4*(min ((x:Rat)-L) (((r:Rat)*↑(max 0 (room2 r x L-30)))/11)+(3*(r:Rat)-1)*h-((x:Rat)-L))

theorem safe (hr : 4600≤r) (hl : 1≤L) (ord : L≤x) (s : full r x L)
    (g : 0≤h) (j : 0<h → 184≤(room2 r x L:Rat) ∧ h≤((room2 r x L:Rat)+134)/19-2*((r:Rat)+4)/625) :
    cash r x L h≤(arm r x L:Rat) ∧ -cash r x L h≤(arm r L x:Rat) := by
  have he : room2 r x L=room2 r L x := by unfold room2;omega
  have m:=Int.mul_nonneg (show 0≤r by omega) (show 0≤max 0 (room2 r x L-30) by omega)
  have e := Rat.intCast_nonneg.mpr m
  have a := Rat.intCast_le_intCast.mpr (show r*max 0 (room2 r x L-30)≤reserve r x L by unfold reserve;omega)
  have b := Rat.intCast_le_intCast.mpr (show 0≤reserve r L x by unfold reserve;rw [←he];omega)
  have t : 4600≤(r:Rat) := by have := Rat.intCast_le_intCast.mpr hr;grind
  have f := Rat.intCast_le_intCast.mpr ord
  have v : (x:Rat)-L≤14*(r:Rat) := by
    have := Rat.intCast_le_intCast.mpr (show x-L≤14*r by unfold full at s;omega)
    grind
  unfold cash arm
  by_cases p0 : 0<h
  · have p1 := scaling t (by grind : 0≤(x:Rat)-L) v p0 (j p0).1 (j p0).2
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
    ∃ h : Rat, 0≤h ∧ (0<h → 184≤(room2 r x L:Rat) ∧ h≤((room2 r x L:Rat)+134)/19-2*((r:Rat)+4)/625) ∧ P x L=cash r x L h

theorem bank {P : Price} (hr : 4600≤r) (l : computed r P) (hx : 1≤x) (hl : 1≤L) (s : full r x L) :
    P x L≤(arm r x L:Rat) ∧ -P x L≤(arm r L x:Rat) := by
  by_cases ord : L≤x
  · obtain ⟨h,g,j,e⟩:=l.2 hl ord s
    rw [e];exact safe hr hl ord s g j
  have ord' : x≤L := by omega
  have s' : full r L x := by unfold full at *;omega
  obtain ⟨h,g,j,e⟩:=l.2 hx ord' s'
  have := safe hr hx ord' s' g j
  rw [l.1 L x,e];grind
end E612.Shift
