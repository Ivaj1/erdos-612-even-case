import TideCurve
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}

theorem axis (s : Step r L x y z R p q w) (d : p+q+w=27) :
    T r R z≤T r x L := by
  have hr := s.hr;have hp:=s.hp;have hw:=s.hw
  have f := s.left;have g:=s.right
  obtain ⟨a,b,c⟩ := lowTotal s (by omega)
  have h := (caps s (by omega)).2
  have k : 2*(q-w)≤13*(q-p) ∧ (z≤r-5 ∨ q-w≤4*(q-p)) ∧
       (z≤2*(r-5) ∨ 4*(q-w)≤11*(q-p)) ∧ (z≤3*(r-5) ∨ q-w≤2*(q-p)) ∧
       (z≤4*(r-5) ∨ 5*(q-w)≤8*(q-p)) := by
    by_cases t : 5*(q-w)≤8*(q-p)
    · omega
    have j : w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
    have v : (2*q-27)*z≤w*((2*q-27)*r+9-q) := by
      conv => lhs;rw [show 2*q-27=q-p-w by omega]
      exact h
    rcases (show (q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18) by omega) with rfl|rfl|rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl|rfl <;> omega
  unfold T wall;grind (branches := 2000)

theorem mirror (hr : 16≤r) (A B : Int) : tent r A B= -tent r B A := by
  by_cases l : A=B
  · subst A
    have v := Int.mul_nonneg (show 0≤450*(r-1) by omega) (show 0≤max 0 (H r B B) by omega)
    have j : shade r B B=0 := by unfold shade;omega
    unfold tent wedge face reserve
    rw [j];split <;> grind
  unfold tent;split <;> split <;> omega

end E612.Tide
