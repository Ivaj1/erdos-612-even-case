import OddFurther
import Odd.PathCodeMasks
import Odd.RampMasks
import Odd.Short

/-! Check a strip by columns. The endpoint of each column is a theorem of
OddFurther. The only uses of the new periods here are bit tests. -/
namespace E612.Odd.Strip

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && every f i

theorem atIndex {n i : ℕ} {f : ℕ → Bool} (h : every f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : i=j
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

/-- These are the high-multiplier cases left out of the negative theorem.
The description is only intended for ranks from 13 onwards. -/
def hole (r t : ℕ) : Prop :=
  (t = 10 ∧ (r ≤ 50 ∨ r = 52)) ∨
  (t = 11 ∧ (r ≤ 31 ∨ (35 ≤ r ∧ r ≤ 38))) ∨
  (t = 12 ∧ (r ≤ 21 ∨ r = 23)) ∨ (t = 13 ∧ r ≤ 17)

instance (r t : ℕ) : Decidable (hole r t) := by unfold hole; infer_instance

def marked (r t : ℕ) :=
  Nat.beq ((Ramp.masks r >>> t)%2) 1 || Nat.beq ((PathCode.masks r >>> t)%2) 1 ||
  (Nat.ble r 69 && Nat.beq ((Short.masks r >>> t)%2) 1)

def known (r t : ℕ) := marked r t || decide (high r t) || test r t

def column (t : ℕ) :=
  every (fun i => known (i+13) t || decide (hole (i+13) t)) (Stroke.threshold t - 13)

def batch (a n : ℕ) := every (fun i => column (i+a)) n

def Region (a b : ℕ) := ∀ t : ℕ, a ≤ t → t < b → column t = true

theorem interval (a n : ℕ) (h : batch a n = true) : Region a (a+n) := by
  intro t ht ht'
  have := atIndex (n:=n) (f:=fun i => column (i+a)) (i:=t-a) h (by omega)
  simpa only [Nat.sub_add_cancel ht] using this

theorem join {a b c : ℕ} (x : Region a b) (y : Region b c) : Region a c := by
  intro t ht ht'
  by_cases e : t < b
  · exact x t ht e
  exact y t (by omega) ht'

set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false

private theorem col10 : Region 10 30 := interval 10 20 (by decide +kernel)
private theorem col30 : Region 30 50 := interval 30 20 (by decide +kernel)
private theorem col50 : Region 50 70 := interval 50 20 (by decide +kernel)
private theorem col70 : Region 70 90 := interval 70 20 (by decide +kernel)
private theorem col90 : Region 90 110 := interval 90 20 (by decide +kernel)
private theorem col110 : Region 110 130 := interval 110 20 (by decide +kernel)
private theorem col130 : Region 130 150 := interval 130 20 (by decide +kernel)
private theorem col150 : Region 150 170 := interval 150 20 (by decide +kernel)
private theorem col170 : Region 170 190 := interval 170 20 (by decide +kernel)
private theorem col190 : Region 190 210 := interval 190 20 (by decide +kernel)
private theorem col210 : Region 210 230 := interval 210 20 (by decide +kernel)
private theorem col230 : Region 230 250 := interval 230 20 (by decide +kernel)
private theorem col250 : Region 250 270 := interval 250 20 (by decide +kernel)
private theorem col270 : Region 270 290 := interval 270 20 (by decide +kernel)
private theorem col290 : Region 290 310 := interval 290 20 (by decide +kernel)
private theorem col310 : Region 310 330 := interval 310 20 (by decide +kernel)
private theorem col330 : Region 330 350 := interval 330 20 (by decide +kernel)
private theorem col350 : Region 350 370 := interval 350 20 (by decide +kernel)
private theorem col370 : Region 370 390 := interval 370 20 (by decide +kernel)
private theorem col390 : Region 390 410 := interval 390 20 (by decide +kernel)
private theorem col410 : Region 410 419 := interval 410 9 (by decide +kernel)

theorem allColumns : Region 10 419 :=
  (join (join (join (join col10 col30) (join col50 (join col70 col90))) (join (join col110 col130) (join col150 (join col170 col190)))) (join (join (join col210 col230) (join col250 (join col270 col290))) (join (join col310 (join col330 col350)) (join col370 (join col390 col410)))))

end E612.Odd.Strip
