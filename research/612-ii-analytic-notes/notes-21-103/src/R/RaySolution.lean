import RayCoefficients
import RayResidue
namespace E612.Rays
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k h s : Int} {c f l : List Int}
variable {e : Args} {K : Int} {L U : Aff}

theorem line12 (hr : 4600≤r) (hs : 0≤s) (hk : s≤50) :
    Counter r (12+s*4) := by
  exact even (t:=⟨12,4⟩) (P:=⟨18,6⟩) (us:=series12)
    (L:=⟨6,2⟩) (U:=⟨22,8⟩) (l:=[94,148,196,219,253])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) (by simp [series12]) check12

theorem line13 (hr : 4600≤r) (hs : 0≤s) (hk : s≤33) :
    Counter r (13+s*6) := by
  exact odd (t:=⟨13,6⟩) (P:=⟨20,9⟩) (us:=series13)
    (L:=⟨1,0⟩) (U:=⟨19,9⟩) (l:=[420,452,555,580,612,635,674,716,725,743,755])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check13

theorem line14 (hr : 4600≤r) (hs : 0≤s) (hk : s≤50) :
    Counter r (14+s*4) := by
  exact even (t:=⟨14,4⟩) (P:=⟨21,6⟩) (us:=series14)
    (L:=⟨7,2⟩) (U:=⟨26,8⟩) (l:=[60,105,151,175,204])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) (by simp [series14]) check14

theorem line15 (hr : 4600≤r) (hs : 0≤s) (hk : s≤33) :
    Counter r (15+s*6) := by
  exact odd (t:=⟨15,6⟩) (P:=⟨23,9⟩) (us:=series15)
    (L:=⟨1,0⟩) (U:=⟨22,9⟩) (l:=[469,555,606,622,671,706,745])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check15

theorem line17 (hr : 4600≤r) (hs : 0≤s) (hk : s≤33) :
    Counter r (17+s*6) := by
  exact odd (t:=⟨17,6⟩) (P:=⟨26,9⟩) (us:=series17)
    (L:=⟨1,0⟩) (U:=⟨25,9⟩) (l:=[428,503,554,606,650,706])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check17

theorem lines (hr : 4600≤r) (ht : 12≤t) (hu : t≤215) : Counter r t := by
  by_cases he : t%2=0
  · by_cases h : t%4=0
    · rw [show t=12+((t-12)/4)*4 by omega]
      exact line12 hr (by omega) (by omega)
    rw [show t=14+((t-14)/4)*4 by omega]
    exact line14 hr (by omega) (by omega)
  by_cases h : t%6=1
  · rw [show t=13+((t-13)/6)*6 by omega]
    exact line13 hr (by omega) (by omega)
  by_cases g : t%6=3
  · rw [show t=15+((t-15)/6)*6 by omega]
    exact line15 hr (by omega) (by omega)
  rw [show t=17+((t-17)/6)*6 by omega]
  exact line17 hr (by omega) (by omega)
end E612.Rays
