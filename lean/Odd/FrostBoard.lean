import Odd.WideSound
import Odd.AtlasLocal

/-! A rectangular board for t = 8. As in WideGeometry, all positions
are read through the same cut function, including both sides of every
page boundary. Only the sum bound is necessary on these cuts. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost
open E612.WideWords
open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Board
open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream
set_option maxHeartbeats 5000000
structure Range8 (a b : ℕ) : Prop where
  low : 46 ≤ a
  ordered : a ≤ b
  high : b ≤ 85
  short : b ≤ a + 2

section
variable {a b i x z n : ℕ}
theorem span8 (h : Range8 a b) : span b < B := by
  have := h.high
  unfold span width rows B
  omega

theorem pos8 (bounds : Range8 a b) (ok : grid b = true) (hx : x<width b) (hz : z < rows) :
    dig ((axes b).X (span b)) (x+width b*z)=x ∧ dig ((axes b).Y (span b)) (x+width b*z)=z := by
  have w : width b ≤ 8190 := by have := bounds.high;unfold width;omega
  have ix := position hx hz
  simp only [grid,Bool.and_eq_true,beq_iff_eq] at ok
  have h := erased ok.2 ix
  rw [flag_ge ((axes b).hX _) (flag_const _ _) (by intro j hj;have := (axes b).bX hj;unfold H;omega)
    (by intro j hj;unfold H;omega) ix] at h
  have g := (((axes b).hX (span b)).add (((axes b).hY _).mul (width b))).get
    (by intro j hj;have := Nat.mul_le_mul ((axes b).bY hj) w;have := (axes b).bX hj;unfold B;omega) ix
  rw [ok.1,←pack_stairs,dig_pack (fun j hj => lt_trans hj (span8 bounds)) ix] at g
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


theorem axes8 (h : Range8 a b) (ok : grid b = true)
    (hi : x+width b*z<n) (hx : x<width b) (hz : z < rows) :
    dig ((axes b).X n) (x+width b*z) = x ∧ dig ((axes b).Y n) (x+width b*z) = z := by
  have hc : x+width b*z+0 < span b := position hx hz
  have d := slice (x:=(axes b).xs) (by decide : 8191<B) hi hc
  have f := slice (x:=(axes b).ys) (by decide : 8191<B) hi hc
  simpa [X,Y,shift] using And.intro (d.trans (pos8 h ok hx hz).1) (f.trans (pos8 h ok hx hz).2)
end

section
variable {s : Stream} {a b x z : ℕ}

def tag8 (T : Board) (b : ℕ) : Bool :=
  let n := span b
  let x := T.X n
  let y := T.Y n
  let m := ge n x (onesAt n 1) &&& ge n y (onesAt n 1) &&&
    ge n (onesAt n (12*b-5)) (x+y)
  blank n (m &&& (T.values ^^^ (ones n*H)))

def limit8 (T : Board) (a b : ℕ) :=
  let n := span b
  Board.limit n a (T.V n 0) (24*a-40) ((T.X n+T.Y n)*2)

def pages8 (s : Stream) (a b : ℕ) :=
  (List.range ((width b+127)/128)).all fun k =>
    let T := s.frame b (rows*k)
    tag8 T b && limit8 T a b && sharp T a b

structure Good8 (s : Stream) (a b : ℕ) : Prop extends Range8 a b where
  axisOK : grid b = true
  pageOK : pages8 s a b = true

theorem checked8 (h : Good8 s a b) (hz : z<width b) :
    (tag8 (s.frame b z) b = true ∧ limit8 (s.frame b z) a b = true) ∧
    sharp (s.frame b z) a b = true := by
  have c := List.all_eq_true.mp h.pageOK (z/rows)
    (List.mem_range.mpr (by unfold rows;omega))
  simpa only [Bool.and_eq_true,frame,Nat.mul_div_cancel_left _ (by unfold rows;decide : 0<rows)] using c

theorem grid8 (h : Good8 s a b) (hx : x<width b) (hz : z<width b) :
    dig ((s.frame b z).X (span b)) (lane b x z)=x ∧
    dig ((s.frame b z).Y (span b)) (lane b x z)=z := by
  have ix := inside (z:=z) hx
  have hr : z%rows < rows := Nat.mod_lt _ (by unfold rows;decide)
  obtain ⟨dx,dy⟩ := pos8 h.toRange8 h.axisOK hx hr
  refine ⟨dx,?_⟩
  have wz : width b ≤ 8190 := by have := h.high;unfold width;omega
  have e := Nat.mod_add_div z rows
  have u := (((axes b).hY (span b)).add (flag_const _ (rows*(z/rows)))).get
    (by intro j hj;have := (axes b).bY hj;unfold B;omega) ix
  rw [show dig ((axes b).Y (span b)) (lane b x z)=z%rows from dy,e] at u
  change dig (cut (span b) 8191 ((axes b).Y (span b) + onesAt (span b) (rows*(z/rows)))) _ = _
  rw [cut,dig_and,(Has.const _ 8191).get (by intros;decide) ix,u,show 8191=2^13-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

theorem mark8 (h : Good8 s a b) (u : 0<x) (v : 0<z) (l : x+z+5 ≤ 12*b) :
    (s.atCell b x z).testBit 26 = true := by
  have bnd := h.high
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
  obtain ⟨dx,dy⟩ := grid8 h hx hz
  have e := erased (checked8 h hz).1.1 ix
  simp only [flag_and] at e
  by_contra hh
  apply e
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [flag_ge (T.hX _) (flag_const _ _) (by intro j hj;have := T.bX hj;unfold H;omega)
      (by intro j hj;decide) ix,dx];exact u
  · rw [flag_ge (T.hY _) (flag_const _ _) (by intro j hj;have := T.bY hj;unfold H;omega)
      (by intro j hj;decide) ix,dy];exact v
  · rw [flag_ge (flag_const _ _) ((T.hX _).add (T.hY _)) (by intro j hj;unfold H;omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;unfold H;omega) ix,dx,dy]
    omega
  · have hm := flag_mask ix
    unfold flag at hm hh ⊢
    simpa [Nat.testBit_xor,hm] using hh

theorem size8 (h : Good8 s a b) (x z : ℕ) :
    8*|s.rate a b x z| ≤ max 0 (12*(a:ℚ)-20-x-z) := by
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
    obtain ⟨dx,dy⟩ := grid8 h inside.1 inside.2
    have hh := (checked8 h inside.2).1.2
    have pr := Stream.price (z:=z) s inside.1
    rw [←pr] at nz
    have t := limitAt hh (((T.hX _).add (T.hY _)).mul 2) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) (by omega) ix nz
    rw [dx,dy,pr] at t
    have t' : (16:ℚ)*delta (s.val b x z)+((x:ℚ)+z)*2*a ≤ ((24*a-40:ℕ):ℚ)*a :=
      by exact_mod_cast t
    rw [Nat.cast_sub (by omega),distance] at t'
    push_cast at t'
    apply le_trans _ (le_max_right _ _)
    rw [abs_div,abs_of_pos ha',le_sub_iff_add_le]
    field_simp
    linarith
  · simp

theorem zero8 (h : Good8 s a b) (e : width b ≤ x+z+1) : s.rate a b x z = 0 := by
  have ha := h.ordered
  have hx : (14:ℚ)*a ≤ (x:ℚ)+z+1 := by
    exact_mod_cast (show 14*a ≤ x+z+1 by unfold width at e;omega)
  have k := size8 h x z
  rw [max_eq_left (by linarith)] at k
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))

theorem grad8 (h : Good8 s a b) (u : 0<x) (v : 0<z)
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
  obtain ⟨dx,dy⟩ := grid8 h (Nat.lt_of_succ_lt hx) (Nat.lt_of_succ_lt hz)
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
  have checks := (checked8 h (Nat.lt_of_succ_lt hz)).2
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

theorem slopes8 (h : Good8 s a b) (u : 0<x) (v : 0<z) :
    (-12 ≤ 100*(s.rate a b (x+1) z - s.rate a b x z) ∧
      100*(s.rate a b (x+1) z - s.rate a b x z) ≤ 51) ∧
    (-12 ≤ 100*(s.rate a b x z - s.rate a b x (z+1)) ∧
      100*(s.rate a b x z - s.rate a b x (z+1)) ≤ 51) ∧
    100*(s.rate a b x (z+1) - s.rate a b (x+1) z) ≤ 8 := by
  by_cases e : x+1<width b ∧ z+1<width b
  · have ha : (0:ℚ)<a := by have := h.low;exact_mod_cast (show 0<a by omega)
    obtain ⟨c,d,f,g,j⟩ := grad8 h u v e.1 e.2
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
  rw [zero8 h (x:=x+1) (z:=z) (by omega),zero8 h (x:=x) (z:=z) (by omega),
    zero8 h (x:=x) (z:=z+1) (by omega)]
  norm_num

theorem control8 (h : Good8 s a b) : Control rates (s.rate a b) where
  hor u v := (slopes8 h u v).1
  ver u v := (slopes8 h u v).2.1
  diag u v := (slopes8 h u v).2.2
end
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost
