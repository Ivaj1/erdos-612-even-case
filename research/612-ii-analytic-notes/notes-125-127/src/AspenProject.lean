import AspenScan
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


variable {o1 o2 : Span}

def Inside (r j : Int) (d : Span) := d.left*r≤j ∧ j<d.right*r
def Line (r j n Y a b c : Int) := a*(n*j)+b*Y≤c*r*n

theorem clipOK (hr : 0<r) (v : Inside r j o1) (h : a*j≤c*r) :
    Inside r j (o1.clip a c) := by
  unfold Inside Span.clip at *
  split
  · rename_i q
    have e:=Int.mul_le_mul_of_nonneg_right
      (Int.ediv_mul_le (-c) (show -a≠0 by omega)) (show 0≤r by omega)
    have k : ((-c)/(-a))*r≤j := by
      apply Int.le_of_mul_le_mul_left _ (show 0< -a by omega);grind
    simp only;rcases Int.le_total o1.left ((-c)/(-a)) with y|y
    · rw [show max o1.left ((-c)/(-a))=(-c)/(-a) by omega];omega
    rw [show max o1.left ((-c)/(-a))=o1.left by omega];omega
  split
  · rename_i q
    have e:=Int.mul_lt_mul_of_pos_right (Int.lt_ediv_add_one_mul_self c q) hr
    have k : j<(c/a+1)*r := by apply Int.lt_of_mul_lt_mul_left _ (show 0≤a by omega);grind
    simp only;rcases Int.le_total o1.right (c/a+1) with y|y
    · rw [show min o1.right (c/a+1)=o1.right by omega];omega
    rw [show min o1.right (c/a+1)=c/a+1 by omega];omega
  split
  · rename_i q;have :=Int.mul_neg_of_neg_of_pos q hr
    rw [show a=0 by omega] at h;omega
  exact v

theorem keepOK (hr : 0<r) (nn : 0<n) (v : Inside r j o1) (h : Line r j n Y a b c)
    (e : n*j+2*Y≤120000*r*n) (u : 0≤Y) : Inside r j (o1.keep a b c) := by
  unfold Line at h;unfold Span.keep;split
  · rename_i q
    have :=Int.mul_le_mul_of_nonneg_left e (show 0≤ -b by omega)
    apply clipOK hr v;apply Int.le_of_mul_le_mul_left _ nn;grind
  have :=Int.mul_nonneg (show 0≤b by omega) u
  apply clipOK hr v;apply Int.le_of_mul_le_mul_left _ nn;grind

theorem bothOK (hr : 0<r) (nn : 0<n) (v : Inside r j o1) (h : Line r j n Y a b c)
    (t : Line r j n Y d e f) : Inside r j (o1.both a b c d e f) := by
  unfold Line at h t;unfold Span.both;split
  · rename_i q
    have :=Int.mul_le_mul_of_nonneg_left h (show 0≤ -e by omega)
    have :=Int.mul_le_mul_of_nonneg_left t (show 0≤b by omega)
    apply clipOK hr v;apply Int.le_of_mul_le_mul_left _ nn;grind
  exact v

theorem trimOK (hr : 0<r) (nn : 0<n) (z : Inside r j o1) (h : Line r j n Y a b c)
    (t : Line r j n Y (-i) (-50) v) : Inside r j (o1.trim a b c i v) := by
  unfold Line at h t;unfold Span.trim;split
  · rename_i q
    have :=Int.mul_le_mul_of_nonneg_left t (show 0≤b by omega)
    apply clipOK hr z;apply Int.le_of_mul_le_mul_left _ nn;grind
  exact z

end E612.Aspen
