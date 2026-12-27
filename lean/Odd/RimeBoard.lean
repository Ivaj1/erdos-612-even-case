import Odd.WideSound

/-! Strip boards in the smaller rank range. The packed data format is the
same as Wide. The corner cuts and all three reserve walls are retained. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North
open E612.WideWords
open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Board
open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream
set_option maxHeartbeats 5000000
structure Range9 (a b : ℕ) : Prop where
  low : 81 ≤ a
  ordered : a ≤ b
  high : b ≤ 192
  short : b ≤ a + 2

section
variable {a b i x z n : ℕ}
theorem span9 (h : Range9 a b) : span b < B := by
  have := h.high
  unfold span width rows B
  omega

theorem pos9 (bounds : Range9 a b) (ok : grid b = true) (hx : x<width b) (hz : z < rows) :
    dig ((axes b).X (span b)) (x+width b*z)=x ∧ dig ((axes b).Y (span b)) (x+width b*z)=z := by
  have w : width b ≤ 8190 := by have := bounds.high;unfold width;omega
  have ix := position hx hz
  simp only [grid,Bool.and_eq_true,beq_iff_eq] at ok
  have h := erased ok.2 ix
  rw [flag_ge ((axes b).hX _) (flag_const _ _) (by intro j hj;have := (axes b).bX hj;unfold H;omega)
    (by intro j hj;unfold H;omega) ix] at h
  have g := (((axes b).hX (span b)).add (((axes b).hY _).mul (width b))).get
    (by intro j hj;have := Nat.mul_le_mul ((axes b).bY hj) w;have := (axes b).bX hj;unfold B;omega) ix
  rw [ok.1,←pack_stairs,dig_pack (fun j hj => lt_trans hj (span9 bounds)) ix] at g
  have e : z=dig ((axes b).Y (span b)) (x+width b*z) := by
    rcases lt_trichotomy z (dig ((axes b).Y (span b)) (x+width b*z)) with l|l|l
    · have lt := Nat.mul_le_mul_right (width b) l
      rw [Nat.succ_mul,Nat.mul_comm z] at lt
      omega
    · exact l
    · have lt := Nat.mul_le_mul_right (width b) l
      rw [Nat.succ_mul,Nat.mul_comm z] at lt
      omega
  rw [←e,Nat.mul_comm z] at g
  exact ⟨by omega,e.symm⟩


theorem axes9 (h : Range9 a b) (ok : grid b = true)
    (hi : x+width b*z<n) (hx : x<width b) (hz : z < rows) :
    dig ((axes b).X n) (x+width b*z) = x ∧ dig ((axes b).Y n) (x+width b*z) = z := by
  have hc : x+width b*z+0 < span b := position hx hz
  have d := slice (x:=(axes b).xs) (by decide : 8191<B) hi hc
  have f := slice (x:=(axes b).ys) (by decide : 8191<B) hi hc
  simpa [X,Y,shift] using And.intro (d.trans (pos9 h ok hx hz).1) (f.trans (pos9 h ok hx hz).2)
end

section
variable {s : Stream} {a b x z : ℕ}

structure Good9 (s : Stream) (a b : ℕ) : Prop extends Range9 a b where
  axisOK : grid b = true
  pageOK : pages s a b = true

theorem pageGood (h : Good9 s a b) (hz : z<width b) :
    (valid (s.frame b z) b = true ∧ walls (s.frame b z) a b = true) ∧
    grad (s.frame b z) a b = true := by
  have c := List.all_eq_true.mp h.pageOK (z/rows)
    (List.mem_range.mpr (by unfold rows;omega))
  simpa only [testPage,Bool.and_eq_true,frame,Nat.mul_div_cancel_left _ (by unfold rows;decide : 0<rows)] using c

theorem grid9 (h : Good9 s a b) (hx : x<width b) (hz : z<width b) :
    dig ((s.frame b z).X (span b)) (lane b x z)=x ∧
    dig ((s.frame b z).Y (span b)) (lane b x z)=z := by
  have ix := inside (z:=z) hx
  have hr : z%rows < rows := Nat.mod_lt _ (by unfold rows;decide)
  obtain ⟨dx,dy⟩ := pos9 h.toRange9 h.axisOK hx hr
  refine ⟨dx,?_⟩
  have wz : width b ≤ 8190 := by have := h.high;unfold width;omega
  have e := Nat.mod_add_div z rows
  have u := (((axes b).hY (span b)).add (flag_const _ (rows*(z/rows)))).get
    (by intro j hj;have := (axes b).bY hj;unfold B;omega) ix
  rw [show dig ((axes b).Y (span b)) (lane b x z)=z%rows from dy,e] at u
  change dig (cut (span b) 8191 ((axes b).Y (span b) + onesAt (span b) (rows*(z/rows)))) _ = _
  rw [cut,dig_and,(Has.const _ 8191).get (by intros;decide) ix,u,show 8191=2^13-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

theorem mark9 (h : Good9 s a b) (u : 0<x) (v : 0<z) (l : lit b (degree b) x z) :
    (s.atCell b x z).testBit 26 = true := by
  have bnd := h.high
  unfold lit degree at l
  have hx : x<width b := by unfold width;omega
  have hz : z<width b := by unfold width;omega
  let T := s.frame b z
  have ix := inside (z:=z) hx
  have tag : dig (s.read b 0 (rows*(z/rows))) (lane b x z) = s.atCell b x z := by
    have t := Stream.window (s:=s) (X:=0) (Z:=rows*(z/rows)) (i:=lane b x z) hx
      (Nat.mod_lt z (by unfold rows;decide : 0<rows)).le (by unfold lane;omega)
    rwa [Nat.div_add_mod] at t
  rw [←readTag tag]
  change flag T.values (lane b x z)
  obtain ⟨dx,dy⟩ := grid9 h hx hz
  have e := erased (pageGood h hz).1.1 ix
  simp only [flag_and] at e
  by_contra hh
  apply e
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [flag_ge (T.hX _) (flag_const _ _) (by intro j hj;have := T.bX hj;unfold H;omega)
      (by intro j hj;decide) ix,dx];exact u
  · rw [flag_ge (T.hY _) (flag_const _ _) (by intro j hj;have := T.bY hj;unfold H;omega)
      (by intro j hj;decide) ix,dy];exact v
  · rw [flag_ge (flag_const _ _) ((T.hX _).add (T.hY _)) (by intro j hj;unfold H;omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;unfold H;omega) ix,dx,dy]
    omega
  · rw [flag_ge (flag_const _ _) (((T.hX _).mul 2).add (T.hY _)) (by intro j hj;unfold H;omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;unfold H;omega) ix,dx,dy]
    omega
  · rw [flag_ge (flag_const _ _) ((T.hX _).add ((T.hY _).mul 2)) (by intro j hj;unfold H;omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;unfold H;omega) ix,dx,dy]
    omega
  · have hm := flag_mask ix
    unfold flag at hm hh ⊢
    simpa [Nat.testBit_xor,hm] using hh
theorem size9 (h : Good9 s a b) (x z : ℕ) :
    8*|s.rate a b x z| ≤ max 0 (reach a (degree a) x z-17) := by
  have lo := h.low
  have ha := h.ordered.trans h.high
  have ha' : (0:ℚ)<a := by exact_mod_cast (show 0<a by omega)
  unfold Stream.rate
  split
  · rename_i inside
    by_cases nz : s.val b x z = 524288
    · simp [nz]
    let T := s.frame b z
    have ix := Stream.inside (z:=z) inside.1
    obtain ⟨dx,dy⟩ := grid9 h inside.1 inside.2
    have hh := (pageGood h inside.2).1.2
    have pr := Stream.price (z:=z) s inside.1
    rw [←pr] at nz
    simp only [walls,Bool.and_eq_true] at hh
    have t := limitAt hh.1.1 (((T.hX _).add (T.hY _)).mul 2) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) (by omega) ix nz
    have l := limitAt hh.1.2 (((T.hX _).mul 2).add (T.hY _)) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) (by omega) ix nz
    have r := limitAt hh.2 ((T.hX _).add ((T.hY _).mul 2)) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) (by omega) ix nz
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

theorem zero9 (h : Good9 s a b) (e : width b ≤ x+z+1) : s.rate a b x z = 0 := by
  have ha := h.ordered
  have hx : (14:ℚ)*a ≤ (x:ℚ)+z+1 := by
    exact_mod_cast (show 14*a ≤ x+z+1 by unfold width at e;omega)
  have r : reach a (degree a) x z ≤ 17 :=
    (min_le_left _ _).trans (by linarith)
  have k := size9 h x z
  rw [max_eq_left (by linarith)] at k
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))

theorem grad9 (h : Good9 s a b) (y : Sharp s a b) (u : 0<x) (v : 0<z)
    (hx : x+1<width b) (hz : z+1<width b) :
    s.val b (x+1) z ≤ s.val b x z + 51*a/100 ∧
    s.val b x z ≤ s.val b (x+1) z + 12*a/100 ∧
    s.val b x z ≤ s.val b x (z+1) + 51*a/100 ∧
    s.val b x (z+1) ≤ s.val b x z + 12*a/100 ∧
    s.val b x (z+1) ≤ s.val b (x+1) z + 8*a/100 := by
  have ha := h.ordered.trans h.high
  have l : width b ≤ 8190 := by have := h.high;unfold width;omega
  let T := s.frame b z
  have ix := inside (z:=z) (Nat.lt_of_succ_lt hx)
  obtain ⟨dx,dy⟩ := grid9 h (Nat.lt_of_succ_lt hx) (Nat.lt_of_succ_lt hz)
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

theorem slopes9 (h : Good9 s a b) (y : Sharp s a b) (u : 0<x) (v : 0<z) :
    (-12 ≤ 100*(s.rate a b (x+1) z - s.rate a b x z) ∧
      100*(s.rate a b (x+1) z - s.rate a b x z) ≤ 51) ∧
    (-12 ≤ 100*(s.rate a b x z - s.rate a b x (z+1)) ∧
      100*(s.rate a b x z - s.rate a b x (z+1)) ≤ 51) ∧
    100*(s.rate a b x (z+1) - s.rate a b (x+1) z) ≤ 8 := by
  by_cases e : x+1<width b ∧ z+1<width b
  · have ha : (0:ℚ)<a := by have := h.low;exact_mod_cast (show 0<a by omega)
    obtain ⟨c,d,f,g,j⟩ := grad9 h y u v e.1 e.2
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
  rw [zero9 h (x:=x+1) (z:=z) (by omega),zero9 h (x:=x) (z:=z) (by omega),
    zero9 h (x:=x) (z:=z+1) (by omega)]
  norm_num

theorem control9 (h : Good9 s a b) (y : Sharp s a b) : Control rates (s.rate a b) where
  hor u v := (slopes9 h y u v).1
  ver u v := (slopes9 h y u v).2.1
  diag u v := (slopes9 h y u v).2.2
end
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North
