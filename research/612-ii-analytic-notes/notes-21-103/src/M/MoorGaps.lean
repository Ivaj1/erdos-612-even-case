import MoorCalm
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

theorem loss15 (c : Fit r b x y p 15 w) (i : Standard r b x f g) (m : p+15+w=26) :
    Pay f g p 15 w := by
  have :=c.hp;have :=c.hw;have :=c.pos
  have s:=c.phase;unfold Shift at s
  have v:=c.low;unfold Floor at v
  obtain ⟨l,h⟩:=c.tight (by omega)
  rw [show p=11-w by omega] at l ⊢
  unfold Pay
  by_cases a : 6≤w
  · have :=Int.mul_le_mul_of_nonneg_right (show p≤5 by omega)
      (show 0≤x+2*y+1000*r*(2*15-27) by omega)
    rw [show p=11-w by omega] at this
    omega
  have a : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl
  · omega
  · have :=i.a2 (by omega) (by omega);omega
  · have :=i.a3 (by omega) (by omega);omega
  · have :=i.a4 (by omega) (by omega);omega
  · have :=i.a5 (by omega) (by omega);omega

theorem loss16 (c : Fit r b x y p 16 w) (i : Standard r b x f g) (m : p+16+w=26) :
    Pay f g p 16 w := by
  have :=c.hp;have :=c.hw;have :=c.pos
  have s:=c.phase;unfold Shift at s
  have v:=c.low;unfold Floor at v
  obtain ⟨l,h⟩:=c.tight (by omega)
  rw [show p=10-w by omega] at l ⊢
  unfold Pay
  by_cases a : 6≤w
  · have :=Int.mul_le_mul_of_nonneg_right (show p≤4 by omega)
      (show 0≤x+2*y+1000*r*(2*16-27) by omega)
    rw [show p=10-w by omega] at this
    have d:=i.b5 (by omega);omega
  have a : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl
  · omega
  · have :=i.b2 (by omega) (by omega);omega
  · have :=i.b3 (by omega) (by omega);omega
  · have :=i.b4 (by omega) (by omega);omega
  · have :=i.b5 (by omega);omega

theorem loss17 (c : Fit r b x y p 17 w) (i : Standard r b x f g) (m : p+17+w=26) :
    Pay f g p 17 w := by
  have :=c.hp;have :=c.hw;have :=c.pos
  have s:=c.phase;unfold Shift at s
  have v:=c.low;unfold Floor at v
  obtain ⟨l,h⟩:=c.tight (by omega)
  rw [show p=9-w by omega] at l ⊢
  unfold Pay
  by_cases a : 5≤w
  · have :=Int.mul_le_mul_of_nonneg_right (show p≤4 by omega)
      (show 0≤x+2*y+1000*r*(2*17-27) by omega)
    rw [show p=9-w by omega] at this
    have d:=i.c4 (by omega);omega
  have a : w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
  rcases a with rfl|rfl|rfl|rfl
  · omega
  · have :=i.c2 (by omega) (by omega);omega
  · have :=i.c3 (by omega) (by omega);omega
  · have :=i.c4 (by omega);omega

theorem loss18 (c : Fit r b x y p 18 w) (i : Standard r b x f g) (m : p+18+w=26) :
    Pay f g p 18 w := by
  have :=c.hp;have :=c.hw;have :=c.pos
  have s:=c.phase;unfold Shift at s
  have v:=c.low;unfold Floor at v
  obtain ⟨l,h⟩:=c.tight (by omega)
  rw [show p=8-w by omega] at l ⊢
  unfold Pay
  by_cases a : 5≤w
  · have :=Int.mul_le_mul_of_nonneg_right (show p≤3 by omega)
      (show 0≤x+2*y+1000*r*(2*18-27) by omega)
    rw [show p=8-w by omega] at this
    have d:=i.b5 (by omega);omega
  have a : w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
  rcases a with rfl|rfl|rfl|rfl
  · omega
  · omega
  · have :=i.b4 (by omega) (by omega);omega
  · have :=i.b5 (by omega);omega

theorem payment (c : Fit r b x y p q w) (i : Standard r b x f g) :
    Pay f g p q w := by
  by_cases t : 27≤p+q+w
  · exact clear c i t
  obtain ⟨a,l,h⟩:=Cliff.defects (view c) (by omega)
  have d : q=15 ∨ q=16 ∨ q=17 ∨ q=18 := by omega
  rcases d with rfl|rfl|rfl|rfl
  · exact loss15 c i a
  · exact loss16 c i a
  · exact loss17 c i a
  · exact loss18 c i a
end E612.Moor
