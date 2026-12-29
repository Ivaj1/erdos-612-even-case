import BowCoefficients
import BowResidue
namespace E612.Bows
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k h s : Int} {c f l : List Int}
variable {e : Args} {K : Int} {L U : Aff}

theorem line12 (hr : 1000≤r) (hs : 0≤s) (hk : s≤32) :
    Counter r (12+s*4) := by
  exact even (t:=⟨12,4⟩) (P:=⟨18,6⟩) (us:=series12)
    (L:=⟨6,2⟩) (U:=⟨22,8⟩) (l:=[906,1449,1930,2159,2499])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) (by simp [series12]) check12

theorem line13 (hr : 1000≤r) :
    Counter r 13 := by
  exact odd (s:=0) (K:=1) (t:=⟨13,0⟩) (P:=⟨20,0⟩) (us:=series13)
    (L:=⟨1,0⟩) (U:=⟨19,0⟩) (l:=[4988,5148,6122,6379,6681,6917,7336,7675,7907,8008,8125])
    hr (by omega) (by omega) (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check13

theorem line14 (hr : 1000≤r) (hs : 0≤s) (hk : s≤32) :
    Counter r (14+s*4) := by
  exact even (t:=⟨14,4⟩) (P:=⟨21,6⟩) (us:=series14)
    (L:=⟨7,2⟩) (U:=⟨26,8⟩) (l:=[590,1030,1486,1736,2025])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) (by simp [series14]) check14

theorem line15 (hr : 1000≤r) :
    Counter r 15 := by
  exact odd (s:=0) (K:=1) (t:=⟨15,0⟩) (P:=⟨23,0⟩) (us:=series15)
    (L:=⟨1,0⟩) (U:=⟨22,0⟩) (l:=[4889,5709,5808,6312,6699,7057,7303,7682])
    hr (by omega) (by omega) (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check15

theorem line17 (hr : 1000≤r) :
    Counter r 17 := by
  exact odd (s:=0) (K:=1) (t:=⟨17,0⟩) (P:=⟨26,0⟩) (us:=series17)
    (L:=⟨1,0⟩) (U:=⟨25,0⟩) (l:=[4528,5277,5742,6086,6440,6721,7301])
    hr (by omega) (by omega) (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check17

theorem line19 (hr : 1000≤r) (hs : 0≤s) (hk : s≤20) :
    Counter r (19+s*6) := by
  exact odd (t:=⟨19,6⟩) (P:=⟨29,9⟩) (us:=series19)
    (L:=⟨1,0⟩) (U:=⟨28,9⟩) (l:=[3951,4945,5007,5383,5686,5849,6321,6633,6810,6991,7053])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check19

theorem line21 (hr : 1000≤r) (hs : 0≤s) (hk : s≤20) :
    Counter r (21+s*6) := by
  exact odd (t:=⟨21,6⟩) (P:=⟨32,9⟩) (us:=series21)
    (L:=⟨1,0⟩) (U:=⟨31,9⟩) (l:=[3723,3769,4551,5030,5399,5827,6244])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check21

theorem line23 (hr : 1000≤r) (hs : 0≤s) (hk : s≤20) :
    Counter r (23+s*6) := by
  exact odd (t:=⟨23,6⟩) (P:=⟨35,9⟩) (us:=series23)
    (L:=⟨1,0⟩) (U:=⟨34,9⟩) (l:=[3702,4387,4728,5340,5896,6387])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check23

theorem lines (hr : 1000≤r) (ht : 12≤t) (hu : t≤143) : Counter r t := by
  by_cases he : t%2=0
  · by_cases h : t%4=0
    · rw [show t=12+((t-12)/4)*4 by omega]
      exact line12 hr (by omega) (by omega)
    rw [show t=14+((t-14)/4)*4 by omega]
    exact line14 hr (by omega) (by omega)
  by_cases h13 : t=13
  · subst t; exact line13 hr
  by_cases h15 : t=15
  · subst t; exact line15 hr
  by_cases h17 : t=17
  · subst t; exact line17 hr
  by_cases h : t%6=1
  · rw [show t=19+((t-19)/6)*6 by omega]
    exact line19 hr (by omega) (by omega)
  by_cases g : t%6=3
  · rw [show t=21+((t-21)/6)*6 by omega]
    exact line21 hr (by omega) (by omega)
  rw [show t=23+((t-23)/6)*6 by omega]
  exact line23 hr (by omega) (by omega)
end E612.Bows
