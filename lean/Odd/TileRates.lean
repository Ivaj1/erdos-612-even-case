import Odd.TileCode
import Odd.GullySound
import Odd.JumpSlope

/-! Horizontal, vertical and diagonal rates on the decoded stream.
The additional row in Stream.frame includes comparisons across page boundaries. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile
open E612.Words Board E612.Odd.Cross.Strip.Slab.Gully.Stream
set_option maxHeartbeats 4000000
variable {s : Stream} {a b x z : ℕ}

def rates : Rates := ⟨51,12,8⟩

def sharp (T : Board) (a b : ℕ) : Bool :=
  let n := span b
  let x := T.X n
  let y := T.Y n
  let m := ge n x (onesAt n 1) &&& ge n y (onesAt n 1) &&&
    ge n (onesAt n (width b-2)) x &&& ge n (onesAt n (width b-2)) y
  let v := T.V n 0
  let r := T.V n 1
  let u := T.V n (width b)
  blank n (m &&& ge n r (v+onesAt n (51*a/100+1))) &&
  blank n (m &&& ge n v (r+onesAt n (12*a/100+1))) &&
  blank n (m &&& ge n v (u+onesAt n (51*a/100+1))) &&
  blank n (m &&& ge n u (v+onesAt n (12*a/100+1))) &&
  blank n (m &&& ge n u (r+onesAt n (8*a/100+1)))


def Sharp (s : Stream) (a b : ℕ) :=
  (List.range ((width b+255)/256)).all (fun k => sharp (s.frame b (rows*k)) a b) = true

theorem gradient (h : Good s a b) (y : Sharp s a b) (u : 0<x) (v : 0<z)
    (hx : x+1<width b) (hz : z+1<width b) :
    s.val b (x+1) z ≤ s.val b x z + 51*a/100 ∧
    s.val b x z ≤ s.val b (x+1) z + 12*a/100 ∧
    s.val b x z ≤ s.val b x (z+1) + 51*a/100 ∧
    s.val b x (z+1) ≤ s.val b x z + 12*a/100 ∧
    s.val b x (z+1) ≤ s.val b (x+1) z + 8*a/100 := by
  have ha := h.ordered.trans h.high
  have l : width b ≤ 2870 := by have := h.high;unfold width;omega
  let T := s.frame b z
  have ix := inside (z:=z) (Nat.lt_of_succ_lt hx)
  obtain ⟨dx,dy⟩ := gridXY h (Nat.lt_of_succ_lt hx) (Nat.lt_of_succ_lt hz)
  have mask : flag (ge (span b) (T.X (span b)) (onesAt (span b) 1) &&&
      ge (span b) (T.Y (span b)) (onesAt (span b) 1) &&&
      ge (span b) (onesAt (span b) (width b-2)) (T.X (span b)) &&&
      ge (span b) (onesAt (span b) (width b-2)) (T.Y (span b))) (lane b x z) := by
    simp only [flag_and]
    rw [flag_ge (T.hX _) (flag_const _ _) (by intro j hj;have := T.bX hj;unfold H;omega)
        (by intros;decide) ix,
      flag_ge (T.hY _) (flag_const _ _) (by intro j hj;have := T.bY hj;unfold H;omega)
        (by intros;decide) ix,
      flag_ge (flag_const _ _) (T.hX _) (by intros;unfold H;omega)
        (by intro j hj;have := T.bX hj;unfold H;omega) ix,
      flag_ge (flag_const _ _) (T.hY _) (by intros;unfold H;omega)
        (by intro j hj;have := T.bY hj;unfold H;omega) ix,dx,dy]
    omega
  have hpage := List.all_eq_true.mp y (z/rows) (List.mem_range.mpr (by unfold rows;omega))
  have checks : sharp (s.frame b z) a b = true := by
    simpa only [frame,Nat.mul_div_cancel_left _ (by unfold rows;decide : 0<rows)] using hpage
  simp only [sharp,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨g₁,g₂⟩,g₃⟩,g₄⟩,g₅⟩ := checks
  have ly : z%rows < rows := Nat.mod_lt _ (by unfold rows;decide)
  have r := priceAt (s:=s) (z:=z) (j:=1) ix (by unfold lane;omega) hx ly.le
  have t := priceAt (s:=s) (z:=z) (j:=width b) (v:=z%rows+1) ix
    (by unfold lane;rw [Nat.mul_succ];omega) (Nat.lt_of_succ_lt hx) ly
  rw [Nat.div_add_mod] at r
  rw [←Nat.add_assoc,Nat.div_add_mod] at t
  rw [←r,←t,←Stream.price (z:=z) s (Nat.lt_of_succ_lt hx)]
  exact ⟨difference g₁ ix mask (by omega),difference g₂ ix mask (by omega),
    difference g₃ ix mask (by omega),difference g₄ ix mask (by omega),
    difference g₅ ix mask (by omega)⟩

theorem slopes (h : Good s a b) (y : Sharp s a b) (u : 0<x) (v : 0<z) :
    (-12 ≤ 100*(s.rate a b (x+1) z - s.rate a b x z) ∧
      100*(s.rate a b (x+1) z - s.rate a b x z) ≤ 51) ∧
    (-12 ≤ 100*(s.rate a b x z - s.rate a b x (z+1)) ∧
      100*(s.rate a b x z - s.rate a b x (z+1)) ≤ 51) ∧
    100*(s.rate a b x (z+1) - s.rate a b (x+1) z) ≤ 8 := by
  by_cases e : x+1<width b ∧ z+1<width b
  · have ha : (0:ℚ)<a := by have := h.low;exact_mod_cast (show 0<a by omega)
    obtain ⟨c,d,f,g,j⟩ := gradient h y u v e.1 e.2
    simp only [Stream.rate,ite_eq_left (show x<width b ∧ z<width b by omega),
      ite_eq_left (show x+1<width b ∧ z<width b by omega),
      ite_eq_left (show x<width b ∧ z+1<width b by omega)]
    have c' := scaled ha c
    have d' := scaled ha d
    have f' := scaled ha f
    have g' := scaled ha g
    have j' := scaled ha j
    norm_num at c' d' f' g' j'
    exact ⟨⟨by linarith,c'⟩,⟨by linarith,f'⟩,j'⟩
  rw [zeroAt h (x:=x+1) (z:=z) (by omega),zeroAt h (x:=x) (z:=z) (by omega),
    zeroAt h (x:=x) (z:=z+1) (by omega)]
  norm_num

theorem control (h : Good s a b) (y : Sharp s a b) : Control rates (s.rate a b) where
  hor u v := (slopes h y u v).1
  ver u v := (slopes h y u v).2.1
  diag u v := (slopes h y u v).2.2

end E612.Odd.Cross.Strip.Slab.Gully.Tile
