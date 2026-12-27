import Odd.RimeRange
import Odd.RimeCycle

/-! From aligned packed price comparisons to the original degree claim. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North
open E612.WideWords Fixed
set_option maxHeartbeats 6000000

section
variable {S : Stream} {a b x y z p q w lo len n i r s : ℕ}

theorem transfer9 (h : Good9 S a b) (f : Row9 a b x z p q w)
    (hp : p≤109) (hq : q≤36) (hw : w≤109)
    (early : lo≤z) (late : z<lo+len) (smallLen : len≤120) (lp : q<lo+p) (sl : 0<lo)
    (e : stripe S a b p q w lo len = true) :
    Paid (S.rate a b) a x (z+p-q) (x+w-q) z p q w := by
  have pl := f.pl
  have wr := f.wr
  have ll := f.ll.1
  have rr := f.rr.1
  have hx : x<width b := by unfold width;omega
  have hz : z<width b := by unfold width;omega
  have hl : z+p-q<width b := by unfold width;omega
  have hr : x+w-q<width b := by unfold width;omega
  have hb := h.high
  have ha : a≤585 := by have := h.ordered;omega
  have bot := h.low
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
  obtain ⟨dx,dy⟩ := axes9 h.toRange9 h.axisOK ix hx hrows
  have li : dig (S.read b 0 (lo+p-q)) i = S.atCell b x (z+p-q) := by
    have g := Stream.window (s:=S) (X:=0) (Z:=lo+p-q) (i:=i) hx (Nat.le_of_succ_le hrows)
      (by unfold i;omega)
    rwa [show lo+p-q+y=z+p-q by omega] at g
  have ri : dig (S.read b (width b+w-q) (lo-1)) i = S.atCell b (x+w-q) z := by
    have high : q≤width b := by have := h.ordered;unfold width;omega
    have g := Stream.window (s:=S) (X:=width b+w-q) (Z:=lo-1) (i:=i) hr hrows
      (by unfold i;rw [Nat.mul_succ];omega)
    rwa [show lo-1+(y+1)=z by omega] at g
  have ls := (Stream.readTag li).mpr (mark9 h f.xp (by omega) f.ll)
  have rs := (Stream.readTag ri).mpr (mark9 h (by omega) f.zp f.rr)
  have low : lo≤8190 := by unfold width at hz;omega
  have hk : (if q≤13 then a else b)≤585 := by split <;> omega
  have small : plus a b q+lo ≤ 51000 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hq
    unfold plus;omega
  have small' : minus a b q ≤ 15831 := by unfold minus;omega
  have de : x+y+(plus a b q+lo)=denN a b x z q + minus a b q := by
    have := sum9 f;omega
  have ox : x*q + minus a b q*p ≤ (x+y+(plus a b q+lo))*p := by
    rw [de,Nat.add_mul,Nat.mul_comm x]
    exact Nat.add_le_add_right (f.left) _
  have oy : y*q + (minus a b q*w+lo*q) ≤ (x+y+(plus a b q+lo))*w := by
    have k := f.right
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
end

section
variable {s : Stream} {a b x z p q w : ℕ}


theorem pay9 (h : Good9 s a b) (y : Sharp s a b) (c : Full9 s a b) (f : Row9 a b x z p q w) :
    Paid (s.rate a b) a x (z+p-q) (x+w-q) z p q w := by
  have pl := f.pl
  have wr := f.wr
  have pp := f.pp
  have wp := f.wp
  by_cases easy : free a p q w
  · have e : (Tile.cost p q w : ℚ) = rate rates p q w := by
      unfold Tile.cost rate rates
      dsimp only
      push_cast
      rfl
    have k : (a:ℚ)*Tile.cost p q w + 100*(27*a+↑(q-9:ℕ)) ≤ 100*a*((p:ℚ)+q+w) := by
      unfold free fee at easy
      exact_mod_cast easy
    rw [e] at k
    have j := (control9 h y).jump (L:=z+p-q) (R:=x+w-q)
      ⟨by omega,f.xp,f.zp,by omega⟩ (show z+p-q+q=z+p by omega) (show x+w-q+q=x+w by omega)
    unfold Paid
    linarith only [k,mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℚ) a)]
  obtain ⟨hp,hq,hw⟩ := small9 h.low f.lo pp wp easy
  let j := (p-1)*36+(w-1)
  have e := c q f.lo hq j (Nat.zero_le _) (by unfold j;omega)
  dsimp only at e
  rw [show j/36+1=p by unfold j;omega,show j%36+1=w by unfold j;omega] at e
  rcases e with no|no|yes
  · exact (easy no).elim
  · exact (no (allowed9 h.toRange9 f)).elim
  obtain ⟨l,u⟩ := bounds9 f
  let m := first9 a b p q w
  let n := last9 a b p q w+1-m
  let i := (z-m)/120
  have pos : 0 < m ∧ q < m+p := by unfold m first9;omega
  have r : i<(n+119)/120 := by unfold i n m;omega
  have pass := List.all_eq_true.mp yes i (List.mem_range.mpr r)
  exact transfer9 h f (lo:=m+i*120) (len:=min 120 (n-i*120))
    (by omega) (by omega) (by omega)
    (by unfold i m;omega) (by unfold i n m;omega)
    (by omega) (by omega) (by omega) pass
end

variable {s : Stream} {a b r d : ℕ}
theorem claim9 (h : Good9 s a b) (y : Sharp s a b) (c : Full9 s a b) (l : a≤r) (u : r≤b) (hd : d=9*(3*r-1)) :
    Claim r d := by
  let G := s.rate a b
  have ha := h.low
  have ar : (a:ℚ) ≤ r := by exact_mod_cast l
  refine Rime.claim (F:=liftPrice G r) ⟨by omega,hd,?_,?_⟩
  · intro x L
    have ad : (degree a:ℚ) ≤ d := by exact_mod_cast (show degree a ≤ d by unfold degree;omega)
    have f : reach a (degree a) x L ≤ reach r d x L := by
      unfold reach
      exact min_le_min (by linarith) (min_le_min (by linarith) (by linarith))
    have upper := (size9 h x L).trans (max_le_max le_rfl (sub_le_sub_right f 17))
    unfold liftPrice reserve
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((r:ℚ)+1)*r)]
    unfold G
    linarith only [mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ ((r:ℚ)+1)*r)]
  intro L x mid z R p q w run
  have t := pay9 h y c (row9 h.toRange9 l u hd run run.live)
  have eq := run.eq
  have he := run.left
  have hr := run.right
  rw [show z+p-q=L by omega,show x+w-q=R by omega] at t
  change Paid G a x L R z p q w at t
  unfold Paid at t
  have f : (q:ℚ) ≤ ((q-9:ℕ):ℚ)+9 := by exact_mod_cast (show q ≤ q-9+9 by omega)
  have pos : (0:ℚ) < a := by exact_mod_cast (show 0<a by omega)
  have k : 0 ≤ (p:ℚ)+q+w-27-(G R z-G x L) := by
    apply nonneg_of_mul_nonneg_right _ pos
    linarith only [t,Nat.cast_nonneg (α:=ℚ) (q-9)]
  have e : (r:ℚ)*(G R z-G x L) ≤ Cross.cost r 9 p q w := by
    unfold Cross.cost
    push_cast
    linarith only [f,t,mul_le_mul_of_nonneg_right ar k]
  unfold liftPrice
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 2*((r:ℚ)+1) by positivity)]
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North
