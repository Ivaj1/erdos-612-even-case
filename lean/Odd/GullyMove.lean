import Odd.GullyGeometry
/-! A translated stripe uses one common lane for the two endpoint prices.
The second window starts a row earlier to avoid signed shifts. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open E612.Words Fixed
set_option maxHeartbeats 5000000
variable {S : Stream} {a b x y z p q w lo len n i r s : ℕ}

theorem compareAt {l r : ℕ} (hi : i<n) (ha : a≤205) (hp : p≤109) (hq : q≤36) (hw : w≤109)
    (e : ¬ flag (ge n (cut n 262143 r + onesAt n (a*27+fee q))
      (cut n 262143 l + onesAt n (a*(p+q+w)+1))) i) :
    dig (cut n 262143 r) i+(a*27+fee q) ≤ dig (cut n 262143 l) i+a*(p+q+w) := by
  let R : Board := ⟨0,0,r⟩
  let L : Board := ⟨0,0,l⟩
  change ¬ flag (ge n (R.V n 0 + onesAt n (a*27+fee q))
      (L.V n 0 + onesAt n (a*(p+q+w)+1))) i at e
  change dig (R.V n 0) i+(a*27+fee q) ≤ dig (L.V n 0) i+a*(p+q+w)
  rw [flag_ge ((R.hV _ _).add (flag_const _ _)) ((L.hV _ _).add (flag_const _ _))
    (by intro t ht;have := R.bV 0 ht;unfold H fee;omega)
    (by
      intro t ht
      have := Nat.mul_le_mul ha (show p+q+w ≤ 254 by omega)
      have := L.bV 0 ht
      unfold H;omega) hi] at e
  omega

theorem refund (ha : 0<a) (hx : x<width b) (hy : y<width b) (hr : r<width b)
    (hs : s<width b)
    (m : S.val b r s+(a*27+fee q) ≤ S.val b x y+a*(p+q+w)) :
    Paid (S.rate a b) a x y r s p q w := by
  unfold Paid Stream.rate
  rw [ite_eq_left ⟨hr,hs⟩,ite_eq_left ⟨hx,hy⟩,←sub_div,mul_div_cancel₀ _ (by positivity : (a:ℚ)≠0)]
  have j : (S.val b r s:ℚ)+((a:ℚ)*27+↑(q-9:ℕ)) ≤ S.val b x y+(a:ℚ)*((p:ℚ)+q+w) :=
    by unfold fee at m;exact_mod_cast m
  linarith
theorem transfer (h : Good S a b) (f : Front a b x z q p w)
    (early : lo≤z) (late : z<lo+len) (smallLen : len≤240) (lp : q<lo+p) (sl : 0<lo)
    (e : stripe S a b p q w lo len = true) :
    Paid (S.rate a b) a x (z+p-q) (x+w-q) z p q w := by
  obtain ⟨_,_,pl,wr,hx,hz,hl,hr,_⟩ := live f
  have hb := h.high
  have ha := h.ordered.trans hb
  have bot := h.low
  have hq := f.hi
  have hp := f.pb
  have hw := f.wb
  let y := z-lo
  let i := x+width b*y
  let n := len*width b
  have yz : y+lo=z := Nat.sub_add_cancel early
  have hy : y<width b := by omega
  have ix : i<n := by
    have st := Nat.mul_le_mul_left (width b) (show y+1≤len by omega)
    rw [Nat.mul_succ,Nat.mul_comm (width b) len] at st
    unfold i n;omega
  have hrows : y+1 ≤ rows := by unfold rows;omega
  let T := axes b
  obtain ⟨dx,dy⟩ := localXY h.toBounds h.axisOK ix hx hrows
  have li : dig (S.read b 0 (lo+p-q)) i = S.atCell b x (z+p-q) := by
    have g := Stream.window (s:=S) (X:=0) (Z:=lo+p-q) (i:=i) hx (Nat.le_of_succ_le hrows)
      (by unfold i;omega)
    rwa [show lo+p-q+y=z+p-q by omega] at g
  have ri : dig (S.read b (width b+w-q) (lo-1)) i = S.atCell b (x+w-q) z := by
    have high : q≤width b := by have := h.ordered;unfold width;omega
    have g := Stream.window (s:=S) (X:=width b+w-q) (Z:=lo-1) (i:=i) hr hrows
      (by unfold i;rw [Nat.mul_succ];omega)
    rwa [show lo-1+(y+1)=z by omega] at g
  have ls := (Stream.readTag li).mpr (Stream.flagAt h f.xp (by omega) f.ll)
  have rs := (Stream.readTag ri).mpr (Stream.flagAt h (by omega) f.zp (Strip.flip.mp f.rr))
  have low : lo≤2870 := by unfold width at hz;omega
  have hk : (if q≤13 then a else b)≤205 := by split <;> omega
  have small : plus a b q+lo ≤ 18000 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hq
    unfold plus;omega
  have small' : minus a b q ≤ 5571 := by unfold minus;omega
  have de : x+y+(plus a b q+lo)=den a b x z q + minus a b q := by
    have := sum_den f;omega
  have ox : x*q + minus a b q*p ≤ (x+y+(plus a b q+lo))*p := by
    rw [de,Nat.add_mul,Nat.mul_comm x]
    exact Nat.add_le_add_right (least_bound f.pos f.pm) _
  have oy : y*q + (minus a b q*w+lo*q) ≤ (x+y+(plus a b q+lo))*w := by
    have k := least_bound f.pos f.wm
    rw [Nat.mul_comm q,show z*q=y*q+lo*q by rw [←Nat.add_mul,yz]] at k
    rw [de,Nat.add_mul]
    omega
  have left := Board.guard ix dx dy small hp hq
    (m:=minus a b q*p) (by have := Nat.mul_le_mul small' hp;omega)
    (T.hX _) (fun _ j => T.bX j) (by rw [dx];exact ox)
  have right := Board.guard ix dx dy small hw hq
    (m:=minus a b q*w+lo*q) (by
      have := Nat.mul_le_mul small' hw;have := Nat.mul_le_mul low hq;omega)
    (T.hY _) (fun _ j => T.bY j) (by rw [dy];exact oy)
  have ok := compareAt (l:=S.read b 0 (lo+p-q)) (r:=S.read b (width b+w-q) (lo-1))
    ix ha hp hq hw (fun bad => erased e ix
      (flag_and.mpr ⟨flag_and.mpr ⟨flag_and.mpr ⟨flag_and.mpr ⟨ls,rs⟩,left⟩,right⟩,bad⟩))
  rw [Stream.readPrice ix li,Stream.readPrice ix ri] at ok
  exact refund (by omega) hx hl hr hz ok
end E612.Odd.Cross.Strip.Slab.Gully
