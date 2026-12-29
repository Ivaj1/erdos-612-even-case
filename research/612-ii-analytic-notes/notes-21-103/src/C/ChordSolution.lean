import ChordCoefficients
import ChordResidue
import TwinClose
import BroadCycle
namespace E612.Chords
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k h s : Int} {c f l : List Int}
variable {e : Args} {K : Int} {L U : Aff}

theorem line12 (hr : 500≤r) (hs : 0≤s) (hk : s≤9) :
    Counter r (12+s*4) := by
  exact even (t:=⟨12,4⟩) (P:=⟨18,6⟩) (us:=series12)
    (L:=⟨6,2⟩) (U:=⟨22,8⟩) (l:=[860,1408,1890,2046,2460])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) (by simp [series12]) check12

theorem line13 (hr : 500≤r) :
    Counter r 13 := by
  exact odd (s:=0) (K:=1) (t:=⟨13,0⟩) (P:=⟨20,0⟩) (us:=series13)
    (L:=⟨1,0⟩) (U:=⟨19,0⟩) (l:=[3424,3911,5069,5182,5750,5937,6184,6336,6677,6727,7085,7447,7655,7776,7877])
    hr (by omega) (by omega) (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check13

theorem line14 (hr : 500≤r) (hs : 0≤s) (hk : s≤8) :
    Counter r (14+s*4) := by
  exact even (t:=⟨14,4⟩) (P:=⟨21,6⟩) (us:=series14)
    (L:=⟨7,2⟩) (U:=⟨26,8⟩) (l:=[571,1003,1460,1778,2002])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) (by simp [series14]) check14

theorem line15 (hr : 500≤r) :
    Counter r 15 := by
  exact odd (s:=0) (K:=1) (t:=⟨15,0⟩) (P:=⟨23,0⟩) (us:=series15)
    (L:=⟨1,0⟩) (U:=⟨22,0⟩) (l:=[4910,5706,5824,6330,6717,7075,7321,7701])
    hr (by omega) (by omega) (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check15

theorem line17 (hr : 500≤r) :
    Counter r 17 := by
  exact odd (s:=0) (K:=1) (t:=⟨17,0⟩) (P:=⟨26,0⟩) (us:=series17)
    (L:=⟨1,0⟩) (U:=⟨25,0⟩) (l:=[4564,5320,5786,6128,6488,6770,7346])
    hr (by omega) (by omega) (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check17

theorem line19 (hr : 500≤r) (hs : 0≤s) (hk : s≤7) :
    Counter r (19+s*6) := by
  exact odd (t:=⟨19,6⟩) (P:=⟨29,9⟩) (us:=series19)
    (L:=⟨1,0⟩) (U:=⟨28,9⟩) (l:=[4333,5319,5707,5779,6268,6445,6914,7227,7398,7573,7646])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check19

theorem line21 (hr : 500≤r) (hs : 0≤s) (hk : s≤7) :
    Counter r (21+s*6) := by
  exact odd (t:=⟨21,6⟩) (P:=⟨32,9⟩) (us:=series21)
    (L:=⟨1,0⟩) (U:=⟨31,9⟩) (l:=[4352,4616,5195,5671,6035,6462,6871])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check21

theorem line23 (hr : 500≤r) (hs : 0≤s) (hk : s≤7) :
    Counter r (23+s*6) := by
  exact odd (t:=⟨23,6⟩) (P:=⟨35,9⟩) (us:=series23)
    (L:=⟨1,0⟩) (U:=⟨34,9⟩) (l:=[4207,5008,5619,5984,6536,7023])
    hr hs hk (by omega) (by simp only [atS];omega) (by simp only [atS];omega)
    (by simp only [atS];omega) (by simp only [atS];omega) check23

theorem lines (hr : 500≤r) (ht : 12≤t)  : Counter r t := by
  by_cases big : 142≤t
  · exact Broad.negative (by omega) big
  by_cases middle : 50≤t ∧ t%2=0 ∨ 67≤t ∧ t%2=1
  · exact Twin.negative hr (by omega) middle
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
end E612.Chords
