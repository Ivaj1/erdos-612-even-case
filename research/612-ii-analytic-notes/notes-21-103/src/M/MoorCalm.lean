import MoorBase
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

theorem clear (c : Fit r b x y p q w) (i : Standard r b x f g) (m : 27≤p+q+w) :
    Pay f g p q w := by
  have :=c.hp;have :=c.hw;have :=c.hq;have :=c.first;have :=c.second;have :=c.top
  have h : 0≤2*q-p-w :=by omega
  have h0:=i.range
  refine ⟨?_,?_⟩
  case refine_2 =>
    have := Int.mul_nonneg (show 0≤g by omega) h;omega
  by_cases z : 3600*(2*q-p-w)≤1000*(51*(p+q+w-27)-2*(q-w)+13*(q-p))
  · have :=Int.mul_le_mul_of_nonneg_right (show f≤3600 by omega) h;omega
  have :=i.calm;have :=i.mid;have :=i.last
  have s:=c.phase;unfold Shift at s
  have v:=c.low;unfold Floor at v
  by_cases e : p+q+w=27
  · have l:=(c.tight (by omega)).2
    have d : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 := by omega
    rw [show p=27-q-w by omega]
    rcases d with rfl|rfl|rfl|rfl|rfl
    · have a : w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
      rcases a with rfl|rfl|rfl|rfl <;> omega
    · have a : w=1 ∨ w=2 ∨ w=3 := by omega
      rcases a with rfl|rfl|rfl <;> omega
    · have a : w=1 ∨ w=2 := by omega
      rcases a with rfl|rfl <;> omega
    · have a : w=1 := by omega
      rcases a with rfl <;> omega
    · have a : w=1 := by omega
      rcases a with rfl <;> omega
  have k0:=c.left;have l:=c.right
  have d : q=11 ∨ q=12 ∨ q=13 ∨ q=14 := by omega
  rcases d with rfl|rfl|rfl|rfl
  · rw [show p=17 by omega] at k0 ⊢;rw [show w=1 by omega] at l ⊢;omega
  · rw [show p=16-w by omega] at k0 ⊢
    have a : w=1 ∨ w=2 ∨ w=3 := by omega
    rcases a with rfl|rfl|rfl <;> omega
  · rw [show p=15-w by omega]
    have a : w=1 ∨ w=2 := by omega
    rcases a with rfl|rfl <;> omega
  · rw [show p=13 by omega] at k0 ⊢;rw [show w=1 by omega] at l ⊢;omega
end E612.Moor
