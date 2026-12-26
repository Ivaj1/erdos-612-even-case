import Odd.WideCode
import Odd.GullyProjection

/-! One high bit, two 13-bit coordinates and a centred 20-bit price field.
Each comparison is on a 27-bit lane with the top bit reserved.
This specializes the arguments in SlabAxis, SlabGuard and SlabSize. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide
open E612.WideWords
set_option maxHeartbeats 6000000

structure Bounds (a b : ℕ) : Prop where
  low : 193 ≤ a
  ordered : a ≤ b
  fits : width b < 2^13

/-- Physical width implies all constants used in the following carry proofs. -/
theorem Bounds.high {a b : ℕ} (h : Bounds a b) : b ≤ 585 := by
  have k := h.fits
  unfold width at k
  omega

theorem remaining {a b : ℕ} (l : 193 ≤ a) (h : a ≤ b) (top : b ≤ 458) :
    Bounds a b := ⟨l,h,by unfold width;omega⟩

section
variable {T : Board} {a b i j x z n : ℕ}
theorem erased {v : ℕ} (h : blank n v = true) (hi : i<n) : ¬ flag v i :=
  clear (eq_of_beq h) hi

theorem flag_const (n v : ℕ) : Has n (onesAt n v) (fun _ => v) := Has.const n v

namespace Board
theorem hX (T : Board) (n : ℕ) : Has n (T.X n) (dig (T.X n)) := has_cut _ _ (by decide)
theorem hY (T : Board) (n : ℕ) : Has n (T.Y n) (dig (T.Y n)) := has_cut _ _ (by decide)
theorem hV (T : Board) (n j : ℕ) : Has n (T.V n j) (dig (T.V n j)) := has_cut _ _ (by decide)
theorem bX (T : Board) (l : i<n) : dig (T.X n) i ≤ 8191 := cut_le _ (by decide) l
theorem bY (T : Board) (l : i<n) : dig (T.Y n) i ≤ 8191 := cut_le _ (by decide) l
theorem bV (T : Board) (j : ℕ) (l : i<n) : dig (T.V n j) i ≤ 1048575 := cut_le _ (by decide) l
theorem slice {c y : ℕ} (small : y<B) (hi : i<n) (hc : i+j<c) :
    dig (cut n y (shift x j)) i = dig (cut c y x) (i+j) := by
  unfold cut shift
  rw [dig_and,dig_and,dig_right,(Has.const n y).get (by intros;exact small) hi,
      (Has.const c y).get (by intros;exact small) hc]
theorem guard {v p q m : ℕ} (hi : i<n) (hx : dig (T.X n) i=x) (hy : dig (T.Y n) i=y)
    (hv : v≤51000) (hp : p≤109) (hq : q≤36) (hm : m≤2100000)
    {c : ℕ} {f : ℕ → ℕ} (l : Has n c f) (u : ∀ j<n, f j≤8191)
    (ok : f i*q+m ≤ (x+y+v)*p) :
    flag (ge n ((T.X n + T.Y n + onesAt n v)*p) (c*q+onesAt n m)) i := by
  rw [flag_ge ((((T.hX _).add (T.hY _)).add (flag_const _ _)).mul p)
    ((l.mul q).add (flag_const _ _))
    (by
      intro t ht
      have bound : dig (T.X n) t+dig (T.Y n) t+v ≤ 67382 := by
        have := T.bX ht;have := T.bY ht;omega
      exact lt_of_le_of_lt (Nat.mul_le_mul bound hp) (by decide))
    (by intro t ht;have := Nat.mul_le_mul (u t ht) hq;unfold H;omega) hi,hx,hy]
  exact ok
def delta (v : ℕ) := (v-524288)+(524288-v)

theorem limitAt {co m : ℕ} {f : ℕ → ℕ} (h : limit n a (T.V n 0) m co = true)
    (u : Has n co f) (hm : m≤16380) (hf : ∀ j<n, f j≤32764)
    (ha : a≤585) (hi : i<n) (nz : dig (T.V n 0) i ≠ 524288) :
    16*delta (dig (T.V n 0) i) + f i*a ≤ m*a := by
  have bnd := Nat.mul_le_mul hm ha
  simp only [limit,Bool.and_eq_true] at h
  have low := erased h.1 hi
  have high := erased h.2 hi
  rw [flag_and,flag_ge (T.hV _ _) (flag_const _ _)
    (by intro j hj;have := T.bV 0 hj;unfold H;omega) (by intros;decide) hi,
    flag_ge (((T.hV _ _).mul 16).add (u.mul a)) (flag_const _ _)
      (by intro j hj;have := Nat.mul_le_mul (hf j hj) ha;have := T.bV 0 hj;unfold H;omega)
      (by intros;unfold H;omega) hi] at low
  rw [flag_and,flag_ge (flag_const _ _) (T.hV _ _) (by intros;decide)
    (by intro j hj;have := T.bV 0 hj;unfold H;omega) hi,
    flag_ge ((flag_const _ _).add (u.mul a)) (((T.hV _ _).mul 16).add (flag_const _ _))
      (by intro j hj;have := Nat.mul_le_mul (hf j hj) ha;unfold H;omega)
      (by intro j hj;have := T.bV 0 hj;unfold H;omega) hi] at high
  unfold delta
  omega

theorem distance (x : ℕ) : (delta x:ℚ) = |(x:ℚ)-524288| := by
  unfold delta
  by_cases h : 524288 ≤ x
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,abs_of_nonneg (by
      have hh : (524288:ℚ) ≤ x := by exact_mod_cast h
      linarith)]
    norm_num
  · have e : x≤524288 := by omega
    rw [Nat.sub_eq_zero_of_le e,Nat.zero_add,Nat.cast_sub e,abs_of_nonpos (by
      have hh : (x:ℚ) ≤ 524288 := by exact_mod_cast e
      linarith)]
    norm_num
theorem difference {k m v : ℕ} (h : blank n (m &&& ge n (T.V n j) (T.V n k+onesAt n (v+1))) = true)
    (hi : i<n) (hm : flag m i) (hv : v≤585) :
    dig (T.V n j) i ≤ dig (T.V n k) i+v := by
  have e := erased h hi
  rw [flag_and,flag_ge (T.hV _ _) ((T.hV _ _).add (flag_const _ _))
    (by intro s hs;have := T.bV j hs;unfold H;omega)
    (by intro s hs;have := T.bV k hs;unfold H;omega) hi] at e
  exact Nat.le_of_not_gt (fun ht => e ⟨hm,by omega⟩)
theorem scaled {v : ℕ} (ha : (0:ℚ)<a) (h : x ≤ z + v*a/100) :
    100*(((x:ℚ)-524288)/a-((z:ℚ)-524288)/a) ≤ v := by
  have j : (100:ℚ)*x ≤ (100:ℚ)*z+v*a := by
    exact_mod_cast (show 100*x ≤ 100*z+v*a by omega)
  field_simp
  linarith
end Board
end

section
variable {s : Stream} {a b c x z h i y j n : ℕ}

theorem modDig (hi : i<n) : dig (x % (1 <<< (27*n))) i = dig x i := by
  have d := pow_dvd_pow B (show 1 ≤ n-i by omega)
  rw [pow_one] at d
  rw [shift_eq,dig_eq,show B^n=B^i*B^(n-i) by rw [← pow_add,Nat.add_sub_of_le hi.le],
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ d,dig_eq]

theorem appendLt (h₁ : x < B^i) (h₂ : y < B^j) :
    x+(y <<< (27*i)) < B^(i+j) := by
  rw [Nat.shiftLeft_eq,Nat.pow_mul]
  change x+y*B^i < _
  rw [pow_add,mul_comm (B^i)]
  have e := Nat.mul_le_mul_right (B^i) h₂
  rw [Nat.succ_mul] at e
  omega

theorem leftDig (hi : i<n) : dig (x+(y <<< (27*n))) i = dig x i := by
  rw [← modDig hi,Nat.shiftLeft_eq,shift_eq, Nat.pow_mul]
  change dig ((x+y*B^n)%B^n) i=_
  rw [Nat.add_mul_mod_self_right,← shift_eq,modDig hi]

theorem rightDig (small : x < B^n) :
    dig (x+(y <<< (27*n))) (i+n) = dig y i := by
  rw [← dig_right,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.pow_mul]
  change dig ((x+y*B^n)/B^n) i=_
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos bpos),Nat.div_eq_of_lt small,zero_add]

namespace Stream

def atCell (s : Stream) (b x z : ℕ) :=
  dig (s.page b (z/rows)) (x + width b * (z%rows))

theorem readCell (hx : x<width b) {X Z : ℕ}
    (e : X+width b*(Z%rows)+i=x+width b*y) (u : y < 2*rows)
    (r : z=Z/rows*rows+y) :
    dig (s.read b X Z) i = s.atCell b x z := by
  unfold read atCell
  dsimp only
  rw [dig_right,add_comm i,e,r]
  have h : (Z/rows*rows+y)/rows = Z/rows+y/rows := by
    rw [mul_comm,Nat.mul_add_div (by unfold rows;decide)]
  rw [h,mul_comm (Z/rows) rows,Nat.mul_add_mod]
  by_cases a : y < rows
  · rw [Nat.div_eq_of_lt a,add_zero,Nat.mod_eq_of_lt a]
    have k := Nat.mul_le_mul_left (width b) a
    rw [Nat.mul_succ] at k
    rw [leftDig (show x+width b*y < span b by unfold span;omega)]
  · have small : s.page b (Z/rows) < B^(span b) := by
      unfold page
      rw [shift_eq]
      exact Nat.mod_lt _ (Nat.pow_pos bpos)
    rw [show y=rows*1+(y-rows) by omega,Nat.mul_add_div (by unfold rows;decide),
        Nat.mul_add_mod, Nat.div_eq_of_lt (by omega : y-rows < rows), add_zero,
        Nat.mod_eq_of_lt (by omega : y-rows < rows),mul_one,Nat.mul_add,
        show x+(width b*rows+width b*(y-rows))=x+width b*(y-rows)+span b by unfold span;omega,
        rightDig small]

theorem window {X Z : ℕ} (hx : x<width b) (hy : y≤rows)
    (eq : X+i=x+width b*y) :
    dig (s.read b X Z) i = s.atCell b x (Z+y) := by
  have r : Z%rows < rows := Nat.mod_lt _ (by unfold rows;decide)
  apply readCell (y:=Z%rows+y) hx
  · rw [mul_add];omega
  · omega
  have := Nat.mod_add_div Z rows
  rw [mul_comm (Z/rows)];omega

theorem readTag (e : dig (s.read b x z) i = s.atCell b c y) :
    flag (s.read b x z) i ↔ (s.atCell b c y).testBit 26 = true := by
  rw [← e]
  unfold dig B flag
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp

def val (s : Stream) (b x z : ℕ) := s.atCell b x z &&& 1048575

theorem readPrice (hi : i<n) (e : dig (s.read b x z) i = s.atCell b c y) :
    dig (cut n 1048575 (s.read b x z)) i = s.val b c y := by
  rw [cut,dig_and,e,(Has.const n 1048575).get (by intros;decide) hi]
  rfl

def rate (s : Stream) (a b x z : ℕ) : ℚ :=
  if x<width b ∧ z<width b then ((s.val b x z:ℚ)-524288)/a else 0
end Stream
end

open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Board

section
variable {a b i x z n : ℕ}

def grid (b : ℕ) : Bool :=
  let n := span b
  let T := axes b
  T.X n + T.Y n * width b == stairs n &&
    blank n (ge n (T.X n) (onesAt n (width b)))

theorem position (hx : x<width b) (hz : z < rows) : x+width b*z < span b := by
  have l := Nat.mul_le_mul_left (width b) hz
  unfold span
  rw [Nat.mul_succ] at l
  omega

theorem smallSpan (h : Bounds a b) : span b < B := by
  have := h.high
  unfold span width rows B
  omega

theorem coord (bounds : Bounds a b) (ok : grid b = true) (hx : x<width b) (hz : z < rows) :
    dig ((axes b).X (span b)) (x+width b*z)=x ∧ dig ((axes b).Y (span b)) (x+width b*z)=z := by
  have w : width b ≤ 8190 := by have := bounds.high;unfold width;omega
  have ix := position hx hz
  simp only [grid,Bool.and_eq_true,beq_iff_eq] at ok
  have h := erased ok.2 ix
  rw [flag_ge ((axes b).hX _) (flag_const _ _) (by intro j hj;have := (axes b).bX hj;unfold H;omega)
    (by intro j hj;unfold H;omega) ix] at h
  have g := (((axes b).hX (span b)).add (((axes b).hY _).mul (width b))).get
    (by intro j hj;have := Nat.mul_le_mul ((axes b).bY hj) w;have := (axes b).bX hj;unfold B;omega) ix
  rw [ok.1,←pack_stairs,dig_pack (fun j hj => lt_trans hj (smallSpan bounds)) ix] at g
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


theorem localXY (h : Bounds a b) (ok : grid b = true)
    (hi : x+width b*z<n) (hx : x<width b) (hz : z < rows) :
    dig ((axes b).X n) (x+width b*z) = x ∧ dig ((axes b).Y n) (x+width b*z) = z := by
  have hc : x+width b*z+0 < span b := position hx hz
  have d := slice (x:=(axes b).xs) (by decide : 8191<B) hi hc
  have f := slice (x:=(axes b).ys) (by decide : 8191<B) hi hc
  simpa [X,Y,shift] using And.intro (d.trans (coord h ok hx hz).1) (f.trans (coord h ok hx hz).2)
end

section
variable {s : Stream} {a b i j x z n : ℕ}

def Stream.frame (s : Stream) (b z : ℕ) : Board :=
  ⟨(axes b).xs,(axes b).Y (span b) + onesAt (span b) (rows*(z/rows)),s.read b 0 (rows*(z/rows))⟩

def valid (T : Board) (b : ℕ) : Bool :=
  let n := span b
  let x := T.X n
  let y := T.Y n
  let m := ge n x (onesAt n 1) &&& ge n y (onesAt n 1) &&&
    ge n (onesAt n (14*b-10)) (x+y) &&&
    ge n (onesAt n (27*b-10)) (x*2+y) &&&
    ge n (onesAt n (27*b-10)) (x+y*2)
  blank n (m &&& (T.values ^^^ (ones n*H)))

def walls (T : Board) (a b : ℕ) : Bool :=
  let n := span b
  let x := T.X n
  let y := T.Y n
  let v := T.V n 0
  Board.limit n a v (28*a-52) ((x+y)*2) &&
  Board.limit n a v (27*a-43) (x*2+y) &&
  Board.limit n a v (27*a-43) (x+y*2)

def grad (T : Board) (a b : ℕ) : Bool :=
  let n := span b
  let x := T.X n
  let y := T.Y n
  let m := ge n x (onesAt n 1) &&& ge n y (onesAt n 1) &&&
    ge n (onesAt n (width b-2)) x &&& ge n (onesAt n (width b-2)) y
  let v := T.V n 0
  let r := T.V n 1
  let u := T.V n (width b)
  blank n (m &&& ge n r (v+onesAt n (85*a/100+1))) &&
  blank n (m &&& ge n v (r+onesAt n (43*a/100+1))) &&
  blank n (m &&& ge n v (u+onesAt n (85*a/100+1))) &&
  blank n (m &&& ge n u (v+onesAt n (43*a/100+1))) &&
  blank n (m &&& ge n u (r+onesAt n (23*a/100+1)))


def testPage (s : Stream) (a b k : ℕ) :=
  let T := s.frame b (rows*k)
  valid T b && walls T a b && grad T a b

def pages (s : Stream) (a b : ℕ) :=
  (List.range ((width b+127)/128)).all (testPage s a b)

structure Good (s : Stream) (a b : ℕ) : Prop extends Bounds a b where
  axisOK : grid b = true
  pageOK : pages s a b = true

namespace Stream

def lane (b x z : ℕ) := x+width b*(z%rows)

theorem inside (hx : x<width b) : lane b x z < span b :=
  position hx (Nat.mod_lt _ (by unfold rows;decide))

theorem pageGood (h : Good s a b) (hz : z<width b) :
    (valid (s.frame b z) b = true ∧ walls (s.frame b z) a b = true) ∧
    grad (s.frame b z) a b = true := by
  have c := List.all_eq_true.mp h.pageOK (z/rows)
    (List.mem_range.mpr (by unfold rows;omega))
  simpa only [testPage,Bool.and_eq_true,frame,Nat.mul_div_cancel_left _ (by unfold rows;decide : 0<rows)] using c

theorem gridXY (h : Good s a b) (hx : x<width b) (hz : z<width b) :
    dig ((s.frame b z).X (span b)) (lane b x z)=x ∧
    dig ((s.frame b z).Y (span b)) (lane b x z)=z := by
  have ix := inside (z:=z) hx
  have hr : z%rows < rows := Nat.mod_lt _ (by unfold rows;decide)
  obtain ⟨dx,dy⟩ := coord h.toBounds h.axisOK hx hr
  refine ⟨dx,?_⟩
  have wz : width b ≤ 8190 := by have := h.high;unfold width;omega
  have e := Nat.mod_add_div z rows
  have u := (((axes b).hY (span b)).add (flag_const _ (rows*(z/rows)))).get
    (by intro j hj;have := (axes b).bY hj;unfold B;omega) ix
  rw [show dig ((axes b).Y (span b)) (lane b x z)=z%rows from dy,e] at u
  change dig (cut (span b) 8191 ((axes b).Y (span b) + onesAt (span b) (rows*(z/rows)))) _ = _
  rw [cut,dig_and,(Has.const _ 8191).get (by intros;decide) ix,u,show 8191=2^13-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

theorem priceAt {u v : ℕ} (hi : i<span b)
    (eq : i+j=u+width b*v) (hu : u<width b) (hv : v≤rows) :
    dig ((s.frame b z).V (span b) j) i = s.val b u (rows*(z/rows)+v) := by
  have t := window (s:=s) (X:=0) (Z:=rows*(z/rows)) (i:=i+j) hu hv (by omega)
  unfold Board.V frame shift
  simp only [cut,dig_and,dig_right,t,(Has.const _ 1048575).get (by intros;decide) hi]
  rfl

theorem price (s : Stream) (hx : x<width b) :
    dig ((s.frame b z).V (span b) 0) (lane b x z)=s.val b x z := by
  have t := priceAt (s:=s) (z:=z) (j:=0) (inside (z:=z) hx) (by unfold lane;omega :
    lane b x z+0=x+width b*(z%rows)) hx (Nat.mod_lt _ (by unfold rows;decide)).le
  rwa [Nat.div_add_mod] at t

theorem flagAt (h : Good s a b) (u : 0<x) (v : 0<z) (l : lit b (degree b) x z) :
    (s.atCell b x z).testBit 26 = true := by
  have bnd := h.high
  unfold lit degree at l
  have hx : x<width b := by unfold width;omega
  have hz : z<width b := by unfold width;omega
  let T := s.frame b z
  have ix := inside (z:=z) hx
  have tag : dig (s.read b 0 (rows*(z/rows))) (lane b x z) = s.atCell b x z := by
    have t := window (s:=s) (X:=0) (Z:=rows*(z/rows)) (i:=lane b x z) hx
      (Nat.mod_lt z (by unfold rows;decide : 0<rows)).le (by unfold lane;omega)
    rwa [Nat.div_add_mod] at t
  rw [←readTag tag]
  change flag T.values (lane b x z)
  obtain ⟨dx,dy⟩ := gridXY h hx hz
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
end Stream
end
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide
