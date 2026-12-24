import Odd.StillCross
import Odd.PulseCore

/-! The three projections of the translation family are injective. A step
of length d can therefore meet each family of grid lines at most d times,
provided the translated segments together span less than one grid unit. -/
namespace E612.Odd.Pulse
open Finset Mesh.Still
set_option maxHeartbeats 1500000

def Spec.radius (ρ : Spec) := ρ.q + 36
def Spec.count (ρ : Spec) := 2*ρ.radius+1

def Fits (ρ : Spec) (f : ℕ → ℤ) :=
  (∀ i < ρ.count, -(ρ.radius:ℤ) ≤ f i ∧ f i ≤ ρ.radius) ∧
  ∀ i < ρ.count, ∀ j < ρ.count, f i = f j → i = j

def first (ρ : Spec) (i : ℕ) : ℤ := i-(ρ.radius:ℤ)
def second (ρ : Spec) (i : ℕ) : ℤ := if i ≤ ρ.radius then i else (i:ℤ)-ρ.count
def last (ρ : Spec) (i : ℕ) : ℤ := -(first ρ i + second ρ i)

theorem fits_first (ρ : Spec) : Fits ρ (first ρ) := by
  unfold Fits first Spec.count
  constructor <;> intros <;> omega

theorem fits_second (ρ : Spec) : Fits ρ (second ρ) := by
  unfold Fits second Spec.count
  constructor <;> intros <;> split_ifs at * <;> omega

theorem fits_last (ρ : Spec) : Fits ρ (last ρ) := by
  unfold Fits last first second Spec.count
  constructor <;> intros <;> split_ifs at * <;> omega

theorem Fits.neg {ρ : Spec} {f : ℕ → ℤ} (h : Fits ρ f) : Fits ρ (fun i => -f i) := by
  constructor
  · intro i hi
    have := h.1 i hi
    dsimp only
    omega
  · intro i hi j hj he
    dsimp only at he
    exact h.2 i hi j hj (by omega)

variable {ρ : Spec} {m v : ℤ} {f : ℕ → ℤ}

theorem many_marks (z : ℤ) (d : ℕ) (hm : 0 < m)
    (wide : 8544*(2*(ρ.radius:ℤ)+d) < m)
    (hv : max 0 v - min 0 v = 8544*(d:ℤ)) (h : Fits ρ f) :
    ∑ i ∈ range ρ.count, mark m (z+8544*f i) (z+8544*f i+v) ≤ (d:ℤ) := by
  let cut := fun i => (z+8544*f i)/m ≠ (z+8544*f i+v)/m
  let J := (range ρ.count).filter cut
  have count : (∑ i ∈ range ρ.count, mark m (z+8544*f i) (z+8544*f i+v)) = J.card := by
    unfold J
    rw [← sum_boole]
    exact sum_congr rfl (fun i _ => by simp only [mark,ne_eq,ite_not])
  rw [count]
  by_cases existsJ : J.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp existsJ,card_empty]
    omega
  have prop : ∀ i ∈ J, i < ρ.count ∧
      ∃ q, z+8544*f i + min 0 v < m*q ∧ m*q ≤ z+8544*f i + max 0 v := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    refine ⟨mem_range.mp ha, cut_between hm ?_⟩
    exact by simp [mark,show (z+8544*f i)/m ≠ (z+8544*f i+v)/m from hb]
  obtain ⟨a,ha,minimal⟩ := exists_min_image J f existsJ
  obtain ⟨ha',q,hq⟩ := prop a ha
  have ha₀ := h.1 a ha'
  have card : J.card ≤ (Ico (f a) (f a+d)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hi',b,hb⟩ := prop i hi
      have hi₀ := h.1 i hi'
      have ge := minimal i hi
      refine mem_Ico.mpr ⟨ge,?_⟩
      have sep : m*b ≤ m*q ∨ m*q+m ≤ m*b := by
        rcases le_or_gt b q with hl|hl
        · exact .inl (mul_le_mul_of_nonneg_left hl hm.le)
        · right
          simpa [mul_add] using mul_le_mul_of_nonneg_left (show q+1 ≤ b by omega) hm.le
      omega
    · intro i hi j hj e
      exact h.2 i (prop i hi).1 j (prop j hj).1 e
  rw [Int.card_Ico] at card
  omega

end E612.Odd.Pulse
