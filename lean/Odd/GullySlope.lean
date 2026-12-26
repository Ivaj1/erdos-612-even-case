import Odd.GullyGeometry
/-! Recover the price bound and all three slopes, including the
cases where one of the two prices comes from the following page. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Stream
open E612.Words Board
set_option maxHeartbeats 4000000
variable {s : Stream} {a b i x z n : ℕ}

theorem size (h : Good s a b) (x z : ℕ) :
    8*|s.rate a b x z| ≤ max 0 (reach a (degree a) x z-17) := by
  have lo := h.low
  have ha := h.ordered.trans h.high
  have ha' : (0:ℚ)<a := by exact_mod_cast (show 0<a by omega)
  unfold rate
  split
  · rename_i inside
    by_cases nz : s.val b x z = 131072
    · simp [nz]
    let T := s.frame b z
    have ix := Stream.inside (z:=z) inside.1
    obtain ⟨dx,dy⟩ := gridXY h inside.1 inside.2
    have hh := (pageGood h inside.2).1.2
    have pr := price (z:=z) s inside.1
    rw [←pr] at nz
    simp only [walls,Bool.and_eq_true] at hh
    have t := limitAt hh.1.1 (((T.hX _).add (T.hY _)).mul 2) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) ha ix nz
    have l := limitAt hh.1.2 (((T.hX _).mul 2).add (T.hY _)) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) ha ix nz
    have r := limitAt hh.2 ((T.hX _).add ((T.hY _).mul 2)) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) ha ix nz
    rw [dx,dy,pr] at t l r
    have t' : (16:ℚ)*delta (s.val b x z)+((x:ℚ)+z)*2*a ≤ ((28*a-52:ℕ):ℚ)*a :=
      by exact_mod_cast t
    have l' : (16:ℚ)*delta (s.val b x z)+((x:ℚ)*2+z)*a ≤ ((27*a-43:ℕ):ℚ)*a :=
      by exact_mod_cast l
    have r' : (16:ℚ)*delta (s.val b x z)+((x:ℚ)+z*2)*a ≤ ((27*a-43:ℕ):ℚ)*a :=
      by exact_mod_cast r
    rw [Nat.cast_sub (by omega),distance] at t' l' r'
    push_cast at t' l' r'
    apply le_trans _ (le_max_right _ _)
    rw [abs_div,abs_of_pos ha',le_sub_iff_add_le]
    unfold reach degree
    rw [le_min_iff,le_min_iff,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith
  · simp

theorem zeroAt (h : Good s a b) (e : width b ≤ x+z+1) : s.rate a b x z = 0 := by
  have ha := h.ordered
  have hx : (14:ℚ)*a ≤ (x:ℚ)+z+1 := by
    exact_mod_cast (show 14*a ≤ x+z+1 by unfold width at e;omega)
  have r : reach a (degree a) x z ≤ 17 :=
    (min_le_left _ _).trans (by linarith)
  have k := size h x z
  rw [max_eq_left (by linarith)] at k
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))

theorem gradient (h : Good s a b) (u : 0<x) (v : 0<z)
    (hx : x+1<width b) (hz : z+1<width b) :
    s.val b (x+1) z ≤ s.val b x z + 85*a/100 ∧
    s.val b x z ≤ s.val b (x+1) z + 43*a/100 ∧
    s.val b x z ≤ s.val b x (z+1) + 85*a/100 ∧
    s.val b x (z+1) ≤ s.val b x z + 43*a/100 ∧
    s.val b x (z+1) ≤ s.val b (x+1) z + 23*a/100 := by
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
  have checks := (pageGood h (Nat.lt_of_succ_lt hz)).2
  simp only [grad,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨g₁,g₂⟩,g₃⟩,g₄⟩,g₅⟩ := checks
  have ly : z%rows < rows := Nat.mod_lt _ (by unfold rows;decide)
  have r := priceAt (s:=s) (z:=z) (j:=1) ix (by unfold lane;omega) hx ly.le
  have t := priceAt (s:=s) (z:=z) (j:=width b) (v:=z%rows+1) ix
    (by unfold lane;rw [Nat.mul_succ];omega) (Nat.lt_of_succ_lt hx) ly
  rw [Nat.div_add_mod] at r
  rw [←Nat.add_assoc,Nat.div_add_mod] at t
  rw [←r,←t,←price (z:=z) s (Nat.lt_of_succ_lt hx)]
  exact ⟨difference g₁ ix mask (by omega),difference g₂ ix mask (by omega),
    difference g₃ ix mask (by omega),difference g₄ ix mask (by omega),
    difference g₅ ix mask (by omega)⟩

theorem slopes (h : Good s a b) (u : 0<x) (v : 0<z) :
    (-43 ≤ 100*(s.rate a b (x+1) z - s.rate a b x z) ∧
      100*(s.rate a b (x+1) z - s.rate a b x z) ≤ 85) ∧
    (-43 ≤ 100*(s.rate a b x z - s.rate a b x (z+1)) ∧
      100*(s.rate a b x z - s.rate a b x (z+1)) ≤ 85) ∧
    100*(s.rate a b x (z+1) - s.rate a b (x+1) z) ≤ 23 := by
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

theorem smooth (h : Good s a b) : Smooth (s.rate a b) where
  hor u v := (slopes h u v).1
  ver u v := (slopes h u v).2.1
  diag u v := (slopes h u v).2.2

end E612.Odd.Cross.Strip.Slab.Gully.Stream
