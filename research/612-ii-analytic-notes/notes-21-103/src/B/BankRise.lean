import BankLoss
namespace E612.Bank
open Bridge Harbor Link Hill Reef
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int} {i n k : Nat} {a u : Harbor.Seq}

theorem bounds (s : Step r L x y z R p q w) (d : L≤x) :
    27≤p+2*q ∧ (2*p+q≤26 → x+L+27-2*p-q≤9*r) := by
  have h := (low s).1
  have hp:=s.hp;have hx:=s.hx;have hl:=s.hL;have hr:=s.hr
  have c := s.start
  unfold sector at c
  have h1 : q*(x+L)≤2*p*(x+L+(2*q-27)*r+9-p) := by
    have := Int.mul_le_mul_of_nonneg_left d (show 0≤q by omega)
    have := congrArg (fun n => p*n) s.triple
    have := congrArg (fun n => p*n) s.left
    have := s.first;grind
  have v : 0≤x+L+(2*q-27)*r+9-p := by
    by_cases hv : x+L+(2*q-27)*r+9-p<0
    · have := Int.mul_pos (show 0<2*p by omega) (show 0< -(x+L+(2*q-27)*r+9-p) by omega)
      have := Int.mul_pos (show 0<q by omega) (show 0<x+L by omega);grind
    omega
  have lo : ∀ b, p≤b → q*(x+L)≤2*b*(x+L+(2*q-27)*r+9) := by
    intro b e
    have := Int.mul_nonneg (show 0≤b-p by omega) v
    have := Int.mul_nonneg (show 0≤b by omega) (show 0≤p by omega)
    grind
  have hi : ∀ b, p≤b → b≤x+L+(2*q-27)*r+9-p → q*(x+L)≤2*b*(x+L+(2*q-27)*r+9-b) := by
    intro b e j
    have := Int.mul_nonneg (show 0≤b-p by omega) (show 0≤x+L+(2*q-27)*r+9-p-b by omega)
    grind
  have bl : q≤13 → 27≤p+2*q ∧ 27≤2*p+q := by
    intro e
    by_cases st : 27≤p+2*q ∧ 27≤2*p+q
    · exact st
    rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have := lo 12 (by omega);omega
    · have := lo 10 (by omega);omega
    · have := lo 8 (by omega);omega
    · have := lo 8 (by omega);omega
    · have := lo 7 (by omega);omega
    · have := lo 7 (by omega);omega
    · have := lo 6 (by omega);omega
  refine ⟨by omega,fun g => ?_⟩
  have cm : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 := by omega
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := hi 6 (by omega) (by omega);omega
  · have := hi 5 (by omega) (by omega);omega
  · by_cases eq : p≤4
    · have := hi 4 eq (by omega);omega
    have := hi 5 (by omega) (by omega);omega
  · have := hi 4 (by omega) (by omega);omega
  · have := hi 4 (by omega) (by omega);omega
  · have := hi 3 (by omega) (by omega);omega
  · have := hi 3 (by omega) (by omega);omega
  · have := hi 2 (by omega) (by omega);omega
  · have := hi 2 (by omega) (by omega);omega
  · have := hi 1 (by omega) (by omega);omega
  · have := hi 1 (by omega) (by omega);omega

theorem rise (s : Step r L x y z R p q w) (d : L≤x) (u : 27≤p+q+w) :
    R-x≤p+q+w-27 ∧ T r R z-T r x L≤p+q+w-27 := by
  obtain ⟨h,b⟩ := bounds s d
  have := s.right;have := s.left
  unfold T;omega
end E612.Bank
