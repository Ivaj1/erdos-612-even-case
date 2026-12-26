import Odd.SlabGuard

/-! A frontier picks a lane in its own row interval. The same lane
reads the two cuts from shifted copies of one immutable board. -/
namespace E612.Odd.Cross.Strip.Slab
open E612.Words Fixed
set_option maxHeartbeats 5000000
variable {T : Board} {a b x z p q w lo hi : ℕ}

theorem transfer (h : Good T a b) (f : Front a b x z q p w)
    (early : lo≤z) (late : z≤hi) (lp : q<lo+p) (sl : 0<lo)
    (e : T.band a b p q w lo hi = true) :
    Paid (T.rate a b) a x (z+p-q) (x+w-q) z p q w := by
  obtain ⟨_,_,pl,wr,hx,hz,hl,hr,_⟩ := live f
  have hb := h.high
  have ha := h.ordered.trans hb
  have bot := h.low
  have hq := f.hi
  have hp := f.pb
  have hw := f.wb
  let y := z-lo
  let i := x+width b*y
  let n := (hi+1-lo)*width b
  have yz : y+lo=z := Nat.sub_add_cancel early
  have hy : y<width b := by omega
  have ix : i<n := by
    have st := Nat.mul_le_mul_left (width b) (show y+1≤hi+1-lo by omega)
    rw [Nat.mul_succ,Nat.mul_comm (width b) (hi+1-lo)] at st
    unfold i n;omega
  obtain ⟨dx,dy⟩ := Board.readXY h ix hx hy
  have li : i+width b*(lo+p-q)=x+width b*(z+p-q) := by
    have eq : z+p-q=y+(lo+p-q) := by omega
    unfold i
    rw [eq,Nat.mul_add,add_assoc]
  have ri : i+(width b*lo+w-q)=(x+w-q)+width b*z := by
    have eq : width b*z=width b*y+width b*lo := by rw [←Nat.mul_add,yz]
    have big : q≤width b*lo := by
      have t := Nat.le_mul_of_pos_right (width b) sl
      have l := h.ordered
      unfold width at *
      omega
    unfold i;omega
  have ls : flag (shift T.values (width b*(lo+p-q))) i := by
    rw [moved,li]
    exact Board.flagAt h f.xp (by omega) f.ll
  have rs : flag (shift T.values (width b*lo+w-q)) i := by
    rw [moved,ri]
    exact Board.flagAt h (by omega) f.zp (Strip.flip.mp f.rr)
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
  have ok := Board.compareAt (T:=T) (j:=width b*(lo+p-q)) (k:=width b*lo+w-q)
    ix ha hp hq hw (fun bad => erased e ix
      (flag_and.mpr ⟨flag_and.mpr ⟨flag_and.mpr ⟨flag_and.mpr ⟨ls,rs⟩,left⟩,right⟩,bad⟩))
  rw [Board.readVal ix li hx hl,Board.readVal ix ri hr hz] at ok
  exact Board.refund (by omega) hx hl hr hz ok

end E612.Odd.Cross.Strip.Slab
