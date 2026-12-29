import SillGauge
namespace E612.Sill
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def slow (p q w : Int) :=
  (q=14 ∧ p+w=12) ∨ (15≤q ∧ q≤19 ∧ p+w=25-q)

theorem lowOrSum (h : Kind p q w) (a : slow p q w)
    (t : cell r p q w ξ η) (g : 16≤r) :
    ξ≤3*r ∨ 90*ξ+176*η≤780*r ∨
    (p=5 ∧ q=16 ∧ w=4) ∨ (p=4 ∧ q=17 ∧ w=4) := by
  obtain ⟨_,_,_,_,f,u⟩:=t
  have b:=Rat.intCast_le_intCast.mpr g
  have :=h.hp;have :=h.hw
  unfold slow at a
  unfold Dune.room at f u
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · have j : p+w=12 := by omega
    rw [show w=12-p by omega] at f u
    by_cases c : p≤6
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr c) (show (0:Rat)≤r by grind)
      exact Or.inl (by grind)
    by_cases e : 7≤p
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr e) (show (0:Rat)≤r by grind)
      exact Or.inr (.inl (by grind))
    exact False.elim (by omega)
  · have j : p+w=10 := by omega
    rw [show w=10-p by omega] at f u
    by_cases c : p≤5
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr c) (show (0:Rat)≤r by grind)
      exact Or.inl (by grind)
    by_cases e : 6≤p
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr e) (show (0:Rat)≤r by grind)
      exact Or.inr (.inl (by grind))
    exact False.elim (by omega)
  · have j : p+w=9 := by omega
    rw [show w=9-p by omega] at f u
    by_cases c : p≤4
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr c) (show (0:Rat)≤r by grind)
      exact Or.inl (by grind)
    by_cases e : 6≤p
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr e) (show (0:Rat)≤r by grind)
      exact Or.inr (.inl (by grind))
    exact Or.inr (.inr (by omega))
  · have j : p+w=8 := by omega
    rw [show w=8-p by omega] at f u
    by_cases c : p≤3
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr c) (show (0:Rat)≤r by grind)
      exact Or.inl (by grind)
    by_cases e : 5≤p
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr e) (show (0:Rat)≤r by grind)
      exact Or.inr (.inl (by grind))
    exact Or.inr (.inr (by omega))
  · have j : p+w=7 := by omega
    rw [show w=7-p by omega] at f u
    by_cases c : p≤3
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr c) (show (0:Rat)≤r by grind)
      exact Or.inl (by grind)
    by_cases e : 4≤p
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr e) (show (0:Rat)≤r by grind)
      exact Or.inr (.inl (by grind))
    exact False.elim (by omega)
  · have j : p+w=6 := by omega
    rw [show w=6-p by omega] at f u
    by_cases c : p≤3
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr c) (show (0:Rat)≤r by grind)
      exact Or.inl (by grind)
    by_cases e : 4≤p
    · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr e) (show (0:Rat)≤r by grind)
      exact Or.inr (.inl (by grind))
    exact False.elim (by omega)
end E612.Sill
