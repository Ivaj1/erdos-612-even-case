import Odd.GullyAxis

/-! Global coordinates on a translated page. An additional row is
read from the next page to check the two slopes at every seam. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open E612.Words
set_option maxHeartbeats 4000000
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
  (List.range ((width b+255)/256)).all (testPage s a b)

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
  have wz : width b ≤ 2870 := by have := h.high;unfold width;omega
  have e := Nat.mod_add_div z rows
  have u := (((axes b).hY (span b)).add (flag_const _ (rows*(z/rows)))).get
    (by intro j hj;have := (axes b).bY hj;unfold B;omega) ix
  rw [show dig ((axes b).Y (span b)) (lane b x z)=z%rows from dy,e] at u
  change dig (cut (span b) 4095 ((axes b).Y (span b) + onesAt (span b) (rows*(z/rows)))) _ = _
  rw [cut,dig_and,(Has.const _ 4095).get (by intros;decide) ix,u,show 4095=2^12-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

theorem priceAt {u v : ℕ} (hi : i<span b)
    (eq : i+j=u+width b*v) (hu : u<width b) (hv : v≤rows) :
    dig ((s.frame b z).V (span b) j) i = s.val b u (rows*(z/rows)+v) := by
  have t := window (s:=s) (X:=0) (Z:=rows*(z/rows)) (i:=i+j) hu hv (by omega)
  unfold Board.V frame shift
  simp only [cut,dig_and,dig_right,t,(Has.const _ 262143).get (by intros;decide) hi]
  rfl

theorem price (s : Stream) (hx : x<width b) :
    dig ((s.frame b z).V (span b) 0) (lane b x z)=s.val b x z := by
  have t := priceAt (s:=s) (z:=z) (j:=0) (inside (z:=z) hx) (by unfold lane;omega :
    lane b x z+0=x+width b*(z%rows)) hx (Nat.mod_lt _ (by unfold rows;decide)).le
  rwa [Nat.div_add_mod] at t

theorem flagAt (h : Good s a b) (u : 0<x) (v : 0<z) (l : lit b (degree b) x z) :
    (s.atCell b x z).testBit 23 = true := by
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
end E612.Odd.Cross.Strip.Slab.Gully
