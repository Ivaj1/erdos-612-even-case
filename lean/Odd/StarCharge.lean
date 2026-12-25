import Odd.StarBudget

/-! A transfer between consecutive positions in the same residue class.
A large centre accounts for both flanks simultaneously. -/
namespace E612.Odd.Discharge

def g (r x : ℕ) := min (8*x) r
def peak (d B : ℕ) := if d < 2*B then 1 else 0

theorem lip (r p P x X : ℕ) (hp : 0 < p) (hP : 0 < P) (e : X+P=x+p) :
    g r X ≤ g r x + 8*(p-1) := by unfold g; omega

variable {r t B P x y p q d : ℕ}
namespace Star
variable (h : Star r t B P x y p q)
include h

theorem one : y*P+B*(p+q-1) ≤ 2*r*P*(p+q-1) := by
  have lo : q ≤ p+q-1 := by have := h.first;omega
  have z := Nat.mul_le_mul_left (2*r*P-B) lo
  have b := h.room
  rw [Nat.sub_mul,Nat.sub_mul] at z
  have a := Nat.mul_le_mul_right q b.le
  have c := Nat.mul_le_mul_right (p+q-1) b.le
  have u := h.right
  zify [a,c] at z u ⊢
  linarith only [z,u]

set_option maxHeartbeats 800000 in
theorem flat (e : p+q+3*P=5*t) (c : P=t ∨ P+1=t) (hd : d+t=3*r*t) :
    r ≤ 8*x ∧ 2*B ≤ d := by
  have es : p+q=5*t-3*P := by omega
  have a := h.star
  have b := h.one
  rw [es] at a b
  have l := h.large
  have z := h.sum
  have low := h.low
  have top := h.top
  have rank := h.rank
  rcases c with rfl | c
  · interval_cases P <;> norm_num at a b z hd l <;> omega
  · subst t
    have : 4 ≤ P := by omega
    have : P ≤ 8 := by omega
    interval_cases P <;> norm_num at a b z hd l <;> omega

set_option maxHeartbeats 900000 in
theorem pay (hd : d+t=3*r*t) {X Y : ℕ} (eX : X+P=x+q) (eY : Y+P=y+p) :
    1000*t + g r X + g r Y + 8*peak d B ≤
      200*(p+q+3*P) + g r x + g r y := by
  have f := h.first; have w := h.last
  have m : peak d B ≤ 1 := by unfold peak;split <;> omega
  rcases h.options with a | ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · have := lip r q P x X w h.pos eX
    have := lip r p P y Y f h.pos eY
    omega
  · obtain ⟨i,j⟩ := h.flat a b hd
    have k := (h.flip.flat (by omega) b hd).1
    simp only [peak,ite_eq_right (not_lt.mpr j),g]
    omega
  · have l := h.left; have v := h.right; have u := h.sum
    have j : p=1 := by omega
    have k : q=1 := by omega
    subst t P p q
    unfold g
    omega
  · have l := h.left; have v := h.right; have u := h.sum
    have k : (p=1 ∧ q=1) ∨ (p=1 ∧ q=2) ∨ (p=2 ∧ q=1) := by omega
    subst t P
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold g <;> omega

end Star
end E612.Odd.Discharge
