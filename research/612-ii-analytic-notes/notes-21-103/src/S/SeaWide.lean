import SeaFull
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def wide (r x L : Int) := r≤L ∧ 2*x≤15*r ∧ 9*r≤x+4*L
theorem wideStep (s : Stage r A B C D p q w k N) (j : wide r A B) : wide r C D := by
  have :=(limit4 s j.1 j.2.1).1
  have :=Lake.order s;have :=s.debit
  unfold wide at *;omega

theorem seven (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : wide r x L) : 7*(27-p-q-w)≤2*q-p-w := by
  by_cases v : 7*(27-p-q-w)≤2*q-p-w
  · exact v
  obtain ⟨_,_,a,b,u⟩:=upperClip s g
  have t:=s.left;have hr:=s.hr;have hp:=s.hp;have hw:=two s g j.1
  have d:=(lowTotal s (by omega)).1
  unfold wide at j
  have f : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|f
  · have :=u 1 1 10 4 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 8 7 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases c : p≤3
    · have :=u 1 0 3 9 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 1 4 16 9 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 5 12 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 4 14 (by decide) (by decide) (by omega) (by omega);omega
  have :=(capR s g).1
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p+w≤3) (by omega : 0≤r)
  omega

theorem surge (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : wide r x L) (v : 2*q-p-w<10*(27-p-q-w)) :
    14*(x+4*L)+15*(x-L)≤175*r-460 := by
  obtain ⟨_,_,a,b,u⟩:=upperClip s g
  have t:=s.left;have hr:=s.hr;have hp:=s.hp;have hw:=two s g j.1
  have d:=(lowTotal s (by omega)).1
  have f : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|f
  · have :=u 1 1 11 3 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 9 6 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 8 8 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 7 10 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 5 13 (by decide) (by decide) (by omega) (by omega);omega
  have :=(capR s g).1
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p+w≤4) (by omega : 0≤r)
  omega
end E612.Sea
