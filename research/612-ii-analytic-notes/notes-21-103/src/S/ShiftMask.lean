import ShiftSum
namespace E612.Shift
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

theorem redReach (s : Jump r L x y z R p q w) (h : p+q+w≤27)
    (u : Position r x L p q w k A B) (ord : B≤A) (bounds : a<A ∧ A<b) :
    (a*((q:Rat)-p)<p*(2*(q:Rat)-27+B)) ∧
    ((q:Rat)-p-w)*B<w*(2*(q:Rat)-27) ∧
    ((q:Rat)-w)*B<w*(b+2*q-27) ∧ B*((q:Rat)-p)<p*(2*(q:Rat)-27+B) := by
  have f:=enough s.toWindow (by omega);unfold legal at f
  have H:=exactSide s u h
  have J:=exactSide (undo s) (reflect s u) (by omega)
  have W : (0:Rat)<w := by have:= Rat.intCast_le_intCast.mpr s.hw;grind
  have V : (0:Rat)<q-(p:Rat) := by have:=Rat.intCast_le_intCast.mpr (show 1≤q-p by omega);grind
  have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt bounds.1) (Rat.le_of_lt V)
  have := Rat.mul_le_mul_of_nonneg_right ord (Rat.le_of_lt V)
  have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt bounds.2) (Rat.le_of_lt W)
  have := (ceiling (undo s) (by omega) (reflect s u)).2
  grind

theorem supportGap {X e u : Rat} (active : h-c*A≤u-e*A) (right : A<X) (steep : e<c) :
    h<u+(c-e)*X := by
  have := Rat.mul_pos (show 0<c-e by grind) (show 0<X-A by grind)
  grind

theorem followed {X e u : Rat} (active : h-c*A≤u-e*A) (right : A<X) (steep : e<c)
    (bill : h<u+(c-e)*X → ((q:Rat)-w)*c-cost p q w≤((q:Rat)-p)*d) :
    rate p q w c d≤cost p q w := by
  have := bill (supportGap active right steep)
  unfold rate;grind

theorem reduceRight (h : p≤w) (c0 : -1≤c)
    (l : rate p q p c d≤cost p q p) : rate p q w c d≤cost p q w := by
  have := Rat.mul_nonneg (show 0≤1+c by grind) (show 0≤(w:Rat)-p by have:=Rat.intCast_le_intCast.mpr h;grind)
  unfold rate cost at *
  grind

theorem firstLine (s : Jump r L x y z R p q w) (h : p+q+w≤27) :
    rate p q w (-1/2) (1/2)≤cost p q w := by
  have := enough s.toWindow (by omega)
  unfold legal at *
  have := Rat.intCast_le_intCast.mpr (show 54≤p+4*q+w by omega)
  unfold rate cost;grind

theorem reset (s : Jump r L x y z R p q w) (h : p+q+w≤27)
    (u : Position r x L p q w k A B) (ord : B≤A) (f : 3≤A) (pos : 0≤d) :
    rate p q w (-1/2) d≤cost p q w := by
  have t:=starter s h u ord f
  have := Rat.intCast_le_intCast.mpr t
  have l:=enough s.toWindow (by omega);unfold legal at l
  have := Rat.mul_nonneg pos (show 0≤(q:Rat)-p by have:=Rat.intCast_le_intCast.mpr (show p≤q by omega);grind)
  unfold rate cost;grind
end E612.Shift
