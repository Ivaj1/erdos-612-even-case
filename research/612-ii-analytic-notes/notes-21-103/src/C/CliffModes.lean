import CliffShape
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}

theorem major (c : Fit r b x y p q w) (a : p+q+w=26) (s : 16≤q ∧ q≤18) :
    Rate r b x p q w := by
  have :=c.hp;have :=c.hw;have :=c.pos
  have t:=c.phase;unfold Shift at t
  have v:=c.low;unfold Floor at v
  obtain ⟨f,g⟩:=c.tight (by omega)
  have e : q=16 ∨ q=17 ∨ q=18 := by omega
  by_cases u : w≤3
  · have i : w=1 ∨ w=2 ∨ w=3 := by omega
    rw [show p=26-q-w by omega] at f
    rcases i with rfl|rfl|rfl <;>rcases e with rfl|rfl|rfl
    all_goals unfold Rate Head Outer;omega
  have j : p≤22-q := by omega
  have aux : p*(x+2*y+1000*r*(2*q-27))≤(22-q)*(x+2*y+1000*r*(2*q-27)) :=
    Int.mul_le_mul_of_nonneg_right j (by
      have := Int.mul_nonneg (show 0≤1000*r by omega) (show 0≤2*q-27 by omega)
      omega)
  rw [show p=26-q-w by omega] at f aux
  rcases e with rfl|rfl|rfl
  all_goals unfold Rate Head Outer;omega

theorem rates (c : Fit r b x y p q w) : Rate r b x p q w := by
  by_cases a : 28≤p+q+w
  · exact paid c a
  by_cases l : p+q+w=27
  · exact quiet c l
  obtain ⟨t,s⟩:=defects c (by omega)
  by_cases e : q=15
  · exact minor c t e
  exact major c t (by omega)

end E612.Cliff
