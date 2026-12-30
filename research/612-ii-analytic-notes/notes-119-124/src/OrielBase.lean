import OrielLine
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem back (hr : 320≤r) (b : 0<B) (up : B*x≤A*r) (lo : y≤x) :
    9900*(speed A B)*(x-y)≤F r x-F r y := by
  have top:=ceiling r y
  rcases active hr x with h|h|h|h|h|h|h|h|h|h|h|h
  · have c : speed A B≤277 := by unfold speed;split <;> repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 108*B<100*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤250 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 120*B<100*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤223 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 140*B<100*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤193 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 160*B<100*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤182 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 200*B<100*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤149 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 250*B<100*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤125 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 300*B<100*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤77 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 335*B<100*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤61 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 400*B<100*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤46 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 450*B<100*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤20 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 500*B<100*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤0 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
end E612.Oriel
