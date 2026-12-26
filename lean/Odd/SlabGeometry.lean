import Odd.SlabAxis

/-! Recover a live cut, including equality at the last integer before
each strict boundary. The high bit and the price are independent. -/
namespace E612.Odd.Cross.Strip.Slab
open E612.Words
set_option maxHeartbeats 4000000
variable {T : Board} {a b i j x z n : ℕ}

structure Good (T : Board) (a b : ℕ) : Prop extends Bounds a b where
  axes : T.axes b = true
  valid : T.valid b = true
  walls : T.walls a b = true
  grad : T.grad a b = true

theorem moved : flag (shift x j) i ↔ flag x (i+j) := by
  unfold flag shift
  rw [Nat.testBit_shiftRight]
  simp only [Nat.mul_add,add_comm,add_assoc]

namespace Board

theorem readVal (hi : i<n) (e : i+j=x+width b*z) (hx : x<width b) (hz : z<width b) :
    dig (T.V n j) i = T.val b x z := by
  have hc : i+j < area b := e.symm ▸ index hx hz
  have d := slice (x:=T.values) (by decide : 262143<B) hi hc
  rw [e] at d
  simpa [V,val,shift] using d

theorem readXY (h : Good T a b) (hi : x+width b*z<n) (hx : x<width b) (hz : z<width b) :
    dig (T.X n) (x+width b*z) = x ∧ dig (T.Y n) (x+width b*z) = z := by
  have hc : x+width b*z+0 < area b := index hx hz
  have d := slice (x:=T.xs) (by decide : 4095<B) hi hc
  have f := slice (x:=T.ys) (by decide : 4095<B) hi hc
  simpa [X,Y,shift] using And.intro (d.trans (loc h.toBounds h.axes hx hz).1)
    (f.trans (loc h.toBounds h.axes hx hz).2)

theorem flagAt (h : Good T a b) (u : 0<x) (v : 0<z) (l : lit b (degree b) x z) :
    flag T.values (x+width b*z) := by
  have bnd := h.high
  unfold lit degree at l
  have hx : x<width b := by unfold width;omega
  have hz : z<width b := by unfold width;omega
  have ix := index hx hz
  obtain ⟨dx,dy⟩ := loc h.toBounds h.axes hx hz
  have e := erased h.valid ix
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
end Board
end E612.Odd.Cross.Strip.Slab
