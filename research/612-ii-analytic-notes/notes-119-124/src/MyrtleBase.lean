import MyrtleLine
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem back (hr : 200≤r) (b : 0<B) (up : B*x≤A*r) (lo : y≤x) :
    9240*(speed A B)*(x-y)≤F r x-F r y := by
  have top:=ceiling r y
  rcases active hr x with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have c : speed A B≤3750 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 105*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤3519 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 168*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤3250 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 210*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤2735 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 280*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤2500 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 420*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤2346 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 480*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤2000 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 560*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤1821 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 630*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤1725 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 720*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤1557 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 840*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤1160 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 1008*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤1000 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 1120*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤741 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 1344*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤625 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 1470*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤334 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 1680*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤67 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
  · have v : 2016*B<420*A := by
      have :=Int.mul_lt_mul_of_pos_left h.2 b
      apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
      grind
    have c : speed A B≤0 := by
      unfold speed
      repeat' first | omega | split
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤x-y by omega)
    rw [Int.mul_assoc];omega
end E612.Myrtle
