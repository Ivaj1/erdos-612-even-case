import Odd.SlabSize

/-! Recover the three rational slope bounds, including the transitions
out of the price board. -/
namespace E612.Odd.Cross.Strip.Slab.Board
open E612.Words
set_option maxHeartbeats 4000000
variable {T : Board} {a b i x z n j k m v : ℕ}

theorem difference (h : blank n (m &&& ge n (T.V n j) (T.V n k+onesAt n (v+1))) = true)
    (hi : i<n) (hm : flag m i) (hv : v≤205) :
    dig (T.V n j) i ≤ dig (T.V n k) i+v := by
  have e := erased h hi
  rw [flag_and,flag_ge (T.hV _ _) ((T.hV _ _).add (flag_const _ _))
    (by intro s hs;have := T.bV j hs;unfold H;omega)
    (by intro s hs;have := T.bV k hs;unfold H;omega) hi] at e
  exact Nat.le_of_not_gt (fun ht => e ⟨hm,by omega⟩)

theorem gradient (h : Good T a b) (u : 0<x) (v : 0<z)
    (hx : x+1<width b) (hz : z+1<width b) :
    T.val b (x+1) z ≤ T.val b x z + 85*a/100 ∧
    T.val b x z ≤ T.val b (x+1) z + 43*a/100 ∧
    T.val b x z ≤ T.val b x (z+1) + 85*a/100 ∧
    T.val b x (z+1) ≤ T.val b x z + 43*a/100 ∧
    T.val b x (z+1) ≤ T.val b (x+1) z + 23*a/100 := by
  have ha := h.ordered.trans h.high
  have l : width b ≤ 2870 := by have := h.high;unfold width;omega
  have ix := index (Nat.lt_of_succ_lt hx) (Nat.lt_of_succ_lt hz)
  obtain ⟨dx,dy⟩ := loc h.toBounds h.axes (Nat.lt_of_succ_lt hx) (Nat.lt_of_succ_lt hz)
  have mask : flag (ge (area b) (T.X (area b)) (onesAt (area b) 1) &&&
      ge (area b) (T.Y (area b)) (onesAt (area b) 1) &&&
      ge (area b) (onesAt (area b) (width b-2)) (T.X (area b)) &&&
      ge (area b) (onesAt (area b) (width b-2)) (T.Y (area b))) (x+width b*z) := by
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
  have checks := h.grad
  simp only [grad,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨g₁,g₂⟩,g₃⟩,g₄⟩,g₅⟩ := checks
  have r := readVal (T:=T) (j:=1) ix (by omega) hx (Nat.lt_of_succ_lt hz)
  have t := readVal (T:=T) (j:=width b) ix (by rw [Nat.mul_succ];omega) (Nat.lt_of_succ_lt hx) hz
  rw [←r,←t]
  exact ⟨difference g₁ ix mask (by omega),difference g₂ ix mask (by omega),
    difference g₃ ix mask (by omega),difference g₄ ix mask (by omega),
    difference g₅ ix mask (by omega)⟩

theorem scaled (ha : (0:ℚ)<a) (h : x ≤ z + v*a/100) :
    100*(((x:ℚ)-131072)/a-((z:ℚ)-131072)/a) ≤ v := by
  have j : (100:ℚ)*x ≤ (100:ℚ)*z+v*a := by
    exact_mod_cast (show 100*x ≤ 100*z+v*a by omega)
  field_simp
  linarith

theorem slopes (h : Good T a b) (u : 0<x) (v : 0<z) :
    (-43 ≤ 100*(T.rate a b (x+1) z - T.rate a b x z) ∧
      100*(T.rate a b (x+1) z - T.rate a b x z) ≤ 85) ∧
    (-43 ≤ 100*(T.rate a b x z - T.rate a b x (z+1)) ∧
      100*(T.rate a b x z - T.rate a b x (z+1)) ≤ 85) ∧
    100*(T.rate a b x (z+1) - T.rate a b (x+1) z) ≤ 23 := by
  by_cases e : x+1<width b ∧ z+1<width b
  · have ha : (0:ℚ)<a := by have := h.low;exact_mod_cast (show 0<a by omega)
    obtain ⟨c,d,f,g,j⟩ := gradient h u v e.1 e.2
    simp only [rate,ite_eq_left (show x<width b ∧ z<width b by omega),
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

theorem smooth (h : Good T a b) : Smooth (T.rate a b) where
  hor u v := (slopes h u v).1
  ver u v := (slopes h u v).2.1
  diag u v := (slopes h u v).2.2

end E612.Odd.Cross.Strip.Slab.Board
