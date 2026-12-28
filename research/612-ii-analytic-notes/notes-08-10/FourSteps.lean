import FourShape
/-! Costs for each layer, using inequalities in the excesses. -/
namespace E612.Fours
open Seams Mixed Charges Ledger
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C H : Int}
variable {c : Int}

theorem odd (r A B : Int) : tent r A B= -tent r B A := by
  have e := limits r (show A≤A by omega)
  unfold tent
  by_cases h : A=B
  · subst B; omega
  split <;> split <;> omega

theorem neutral (s : Step r L x y z R p q w) (m : p+q+w=27)
    (pp : 4≤p) (ww : 4≤w) :
    tent r R z-tent r x L≤ -(base r)*(3*(q-9)) := by
  have h := (minimum_cap s).1 (by omega)
  have a := s.left; have b := s.right
  have h1 := both s (by omega) pp ww; have h2 := both (flip s) (by omega) ww pp
  have aa : bar r z≤bar r L := by unfold bar; omega
  have bb : bar r x≤bar r R := by unfold bar; omega
  have aa' : hood r R z≤hood r x L := by unfold hood; omega
  have bb' : hood r L x≤hood r z R := by unfold hood; omega
  have n1 : 0≤bar r z := by unfold bar; omega
  have n2 : 0≤bar r L := by unfold bar; omega
  have n3 : 0≤hood r R z := by unfold hood; omega
  have n4 : 0≤hood r x L := by unfold hood; omega
  have n5 : 0≤bar r x := by unfold bar; omega
  have n6 : 0≤hood r L x := by unfold hood; omega
  unfold tent
  split <;> split
  · rw [oneLess s.hr (by omega) h2.2,oneLess s.hr (by omega) h1.1]
    unfold face strip base; split <;> omega
  · omega
  · rw [oneLess s.hr (by omega) h2.1,oneLess s.hr (by omega) h1.1]
    unfold face strip base; split <;> omega
  rw [oneLess s.hr (by omega) h2.1,oneLess s.hr (by omega) h1.2]
  unfold face strip base; split <;> omega

theorem oneDown (s : Step r L x y z R p q w) (m : p+q+w=26)
    (pp : 4≤p) (ww : 4≤w) :
    tent r R z-tent r x L≤ -1920-base r*(3*(q-9)) := by
  have h := (minimum_cap s).1 (by omega)
  have a := s.left; have b := s.right
  have e := (peak s (by omega)).2.1
  rw [odd r R z,middle s (by omega) pp ww,middle (flip s) (by omega) ww pp]
  unfold strip base
  split <;> split <;> split <;> omega

theorem down (s : Step r L x y z R p q w) (m : p+q+w<27)
    (pp : 4≤p) (ww : 4≤w) :
    tent r R z-tent r x L≤1920*(p+q+w-27)-base r*(3*(q-9)) := by
  by_cases g : p+q+w=26
  · have := oneDown s g pp ww; omega
  have h := (minimum_cap s).1 (by omega)
  have a := s.left; have b := s.right
  rw [odd r R z,inside s (by omega) pp ww,inside (flip s) (by omega) ww pp]
  unfold base
  split <;> omega

theorem upper (s : Step r L x y z R p q w) (m : p+q+w≥28)
    (k : (4≤p ∧ 4≤w) ∨ 31≤p+q+w) :
    tent r R z-tent r x L≤1920*(p+q+w-27)-120*max 0 (q-9) := by
  let C := 1920*(p+q+w-27)-120*max 0 (q-9)
  have h := (sum_pair s).1
  have j : p+q+w≤30 → 9≤q := by
    intro le
    obtain ⟨_,g,hK,v⟩ := sum_pair s
    have z' := Seams.nn (show 0≤23-p-w by omega) hK
    have key : q*(x+z)≤23*(x+z+(2*q-27)*r+9-q) := by grind
    have := s.hr
    by_cases gt : q≤8
    · rcases (show q=7 ∨ q=8 by omega) with rfl|rfl <;> omega
    omega
  have l := (minimum_cap s).2
  have pp := s.hp; have ww := s.hw
  have a := s.left; have b := s.right
  have t : 520*(R-z)-520*(x-L)≤C := by unfold C; omega
  have nn : 0≤C := by unfold C; omega
  have f : cap r R z-cap r x L≤C ∧ cap r L x-cap r z R≤C := by unfold cap C; omega
  have aa : strip r R z+bar r z-(strip r x L+bar r L)≤C := by
    unfold strip bar base C; split <;> omega
  have bb : strip r L x+bar r x-(strip r z R+bar r R)≤C := by
    unfold strip bar base C; split <;> omega
  have aa' : strip r R z+hood r R z-(strip r x L+hood r x L)≤C := by
    unfold strip hood base C; split <;> omega
  have bb' : strip r L x+hood r L x-(strip r z R+hood r z R)≤C := by
    unfold strip hood base C; split <;> omega
  change tent r R z-tent r x L≤C
  unfold tent
  split <;> split
  · unfold wedge face; omega
  · have := limits r (show z≤R by omega); have := limits r (show x≤L by omega); omega
  · have := limits r (show R≤z by omega); have := limits r (show L≤x by omega); omega
  unfold wedge face; omega
end E612.Fours
