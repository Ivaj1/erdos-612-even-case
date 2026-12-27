import Odd.FrostRange
import Odd.FrostCycle

/-! From aligned packed price comparisons to the original degree claim. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost
open E612.WideWords Fixed
set_option maxHeartbeats 6000000

def Paid8 (G : ℕ → ℕ → ℚ) (a x L R z p q w : ℕ) :=
  (a:ℚ)*(G R z-G x L) + ((q-8:ℕ):ℚ) ≤ a*((p:ℚ)+q+w-24)

section
variable {S : Stream} {a b x y z p q w lo len n i r s : ℕ}

theorem compare8 {l r : ℕ} (hi : i<n) (ha : a≤585) (hp : p≤109) (hq : q≤36) (hw : w≤109)
    (e : ¬ flag (ge n (cut n 1048575 r + onesAt n (a*24+fee8 q))
      (cut n 1048575 l + onesAt n (a*(p+q+w)+1))) i) :
    dig (cut n 1048575 r) i+(a*24+fee8 q) ≤ dig (cut n 1048575 l) i+a*(p+q+w) := by
  let R : Board := ⟨0,0,r⟩
  let L : Board := ⟨0,0,l⟩
  change ¬ flag (ge n (R.V n 0 + onesAt n (a*24+fee8 q))
      (L.V n 0 + onesAt n (a*(p+q+w)+1))) i at e
  change dig (R.V n 0) i+(a*24+fee8 q) ≤ dig (L.V n 0) i+a*(p+q+w)
  rw [flag_ge ((R.hV _ _).add (flag_const _ _)) ((L.hV _ _).add (flag_const _ _))
    (by intro t ht;have := R.bV 0 ht;unfold H fee8;omega)
    (by
      intro t ht
      have := Nat.mul_le_mul ha (show p+q+w ≤ 254 by omega)
      have := L.bV 0 ht
      unfold H;omega) hi] at e
  omega

theorem refund8 (ha : 0<a) (hx : x<width b) (hy : y<width b) (hr : r<width b)
    (hs : s<width b)
    (m : S.val b r s+(a*24+fee8 q) ≤ S.val b x y+a*(p+q+w)) :
    Paid8 (S.rate a b) a x y r s p q w := by
  unfold Paid8 Stream.rate
  rw [ite_eq_left ⟨hr,hs⟩,ite_eq_left ⟨hx,hy⟩,←sub_div,mul_div_cancel₀ _ (by positivity : (a:ℚ)≠0)]
  have j : (S.val b r s:ℚ)+((a:ℚ)*24+↑(q-8:ℕ)) ≤ S.val b x y+(a:ℚ)*((p:ℚ)+q+w) :=
    by unfold fee8 at m;exact_mod_cast m
  linarith
theorem transfer8 (h : Good8 S a b) (f : Row8 a b x z p q w)
    (hp : p≤109) (hq : q≤36) (hw : w≤109)
    (early : lo≤z) (late : z<lo+len) (smallLen : len≤120) (lp : q<lo+p) (sl : 0<lo)
    (e : stripe8 S a b p q w lo len = true) :
    Paid8 (S.rate a b) a x (z+p-q) (x+w-q) z p q w := by
  have pl := f.pl
  have wr := f.wr
  have ll := f.ll
  have rr := f.rr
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
  obtain ⟨dx,dy⟩ := axes8 h.toRange8 h.axisOK ix hx hrows
  have li : dig (S.read b 0 (lo+p-q)) i = S.atCell b x (z+p-q) := by
    have g := Stream.window (s:=S) (X:=0) (Z:=lo+p-q) (i:=i) hx (Nat.le_of_succ_le hrows)
      (by unfold i;omega)
    rwa [show lo+p-q+y=z+p-q by omega] at g
  have ri : dig (S.read b (width b+w-q) (lo-1)) i = S.atCell b (x+w-q) z := by
    have high : q≤width b := by have := h.ordered;unfold width;omega
    have g := Stream.window (s:=S) (X:=width b+w-q) (Z:=lo-1) (i:=i) hr hrows
      (by unfold i;rw [Nat.mul_succ];omega)
    rwa [show lo-1+(y+1)=z by omega] at g
  have ls := (Stream.readTag li).mpr (mark8 h f.xp (by omega) f.ll)
  have rs := (Stream.readTag ri).mpr (mark8 h (by omega) f.zp f.rr)
  have low : lo≤8190 := by unfold width at hz;omega
  have hk : (if q≤12 then a else b)≤585 := by split <;> omega
  have small : plus8 a b q+lo ≤ 51000 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hq
    unfold plus8;omega
  have small' : minus8 a b q ≤ 15831 := by unfold minus8;omega
  have de : x+y+(plus8 a b q+lo)=den8 a b x z q + minus8 a b q := by
    have := sum8 f;omega
  have ox : x*q + minus8 a b q*p ≤ (x+y+(plus8 a b q+lo))*p := by
    rw [de,Nat.add_mul,Nat.mul_comm x]
    exact Nat.add_le_add_right (f.left) _
  have oy : y*q + (minus8 a b q*w+lo*q) ≤ (x+y+(plus8 a b q+lo))*w := by
    have k := f.right
    rw [Nat.mul_comm q,show z*q=y*q+lo*q by rw [←Nat.add_mul,yz]] at k
    rw [de,Nat.add_mul]
    omega
  have left := Board.guard ix dx dy small hp hq
    (m:=minus8 a b q*p) (by have := Nat.mul_le_mul small' hp;omega)
    (T.hX _) (fun _ j => T.bX j) (by rw [dx];exact ox)
  have right := Board.guard ix dx dy small hw hq
    (m:=minus8 a b q*w+lo*q) (by
      have := Nat.mul_le_mul small' hw;have := Nat.mul_le_mul low hq;omega)
    (T.hY _) (fun _ j => T.bY j) (by rw [dy];exact oy)
  have ok := compare8 (l:=S.read b 0 (lo+p-q)) (r:=S.read b (width b+w-q) (lo-1))
    ix ha hp hq hw (fun bad => erased e ix
      (flag_and.mpr ⟨flag_and.mpr ⟨flag_and.mpr ⟨flag_and.mpr ⟨ls,rs⟩,left⟩,right⟩,bad⟩))
  rw [Stream.readPrice ix li,Stream.readPrice ix ri] at ok
  exact refund8 (by omega) hx hl hr hz ok
end

section
variable {s : Stream} {a b x z p q w : ℕ}


theorem pay8 (h : Good8 s a b) (c : Full8 s a b) (f : Row8 a b x z p q w) :
    Paid8 (s.rate a b) a x (z+p-q) (x+w-q) z p q w := by
  have pl := f.pl
  have wr := f.wr
  have pp := f.pp
  have wp := f.wp
  by_cases easy : free8 a p q w
  · have e : (Tile.cost p q w : ℚ) = rate rates p q w := by
      unfold Tile.cost rate rates
      dsimp only
      push_cast
      rfl
    have k : (a:ℚ)*Tile.cost p q w + 100*(24*a+↑(q-8:ℕ)) ≤ 100*a*((p:ℚ)+q+w) := by
      unfold free8 fee8 at easy
      exact_mod_cast easy
    rw [e] at k
    have j := (control8 h).jump (L:=z+p-q) (R:=x+w-q)
      ⟨by omega,f.xp,f.zp,by omega⟩ (show z+p-q+q=z+p by omega) (show x+w-q+q=x+w by omega)
    unfold Paid8
    linarith only [k,mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℚ) a)]
  obtain ⟨hp,hq,hw⟩ := small8 h.low f.lo pp wp easy
  let j := (p-1)*30+(w-1)
  have e := c q f.lo hq j (Nat.zero_le _) (by unfold j;omega)
  dsimp only at e
  rw [show j/30+1=p by unfold j;omega,show j%30+1=w by unfold j;omega] at e
  rcases e with no|no|yes
  · exact (easy no).elim
  · exact (no (allowed8 h.toRange8 f)).elim
  obtain ⟨l,u⟩ := bounds8 f
  let m := first8 a b p q w
  let n := last8 a b p q w+1-m
  let i := (z-m)/120
  have pos : 0 < m ∧ q < m+p := by unfold m first8;omega
  have r : i<(n+119)/120 := by unfold i n m;omega
  have pass := List.all_eq_true.mp yes i (List.mem_range.mpr r)
  exact transfer8 h f (lo:=m+i*120) (len:=min 120 (n-i*120))
    (by omega) (by omega) (by omega)
    (by unfold i m;omega) (by unfold i n m;omega)
    (by omega) (by omega) (by omega) pass
end

variable {s : Stream} {a b r d : ℕ}
theorem claim8 (h : Good8 s a b) (c : Full8 s a b) (l : a≤r) (u : r≤b) (hd : d=8*(3*r-1)) :
    Claim r d := by
  let G := s.rate a b
  have ha := h.low
  have ar : (a:ℚ) ≤ r := by exact_mod_cast l
  refine Short.Frost.claim (F:=liftPrice G r) (t:=8) ⟨by omega,by decide,hd,?_,?_⟩
  · intro x L
    have ad : 24*(a:ℚ) ≤ d+8 := by exact_mod_cast (show 24*a ≤ d+8 by omega)
    have f : 12*(a:ℚ)-20-x-L ≤ (d:ℚ)/2-x-L-16 := by linarith
    have upper := (size8 h x L).trans (max_le_max le_rfl f)
    unfold liftPrice Short.room Short.reserve
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((r:ℚ)+1)*r)]
    unfold G
    linarith only [mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ ((r:ℚ)+1)*r)]
  intro L x y z R p q w run live
  have t := pay8 h c (row8 h.toRange8 l u hd run live)
  have eq := run.eq
  have he := run.left
  have hr := run.right
  rw [show z+p-q=L by omega,show x+w-q=R by omega] at t
  change Paid8 G a x L R z p q w at t
  unfold Paid8 at t
  have f : (q:ℚ) ≤ ((q-8:ℕ):ℚ)+8 := by exact_mod_cast (show q ≤ q-8+8 by omega)
  have pos : (0:ℚ) < a := by exact_mod_cast (show 0<a by omega)
  have k : 0 ≤ (p:ℚ)+q+w-24-(G R z-G x L) := by
    apply nonneg_of_mul_nonneg_right _ pos
    linarith only [t,Nat.cast_nonneg (α:=ℚ) (q-8)]
  have e : (r:ℚ)*(G R z-G x L) ≤ Cross.cost r 8 p q w := by
    unfold Cross.cost
    push_cast
    linarith only [f,t,mul_le_mul_of_nonneg_right ar k]
  unfold liftPrice
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 2*((r:ℚ)+1) by positivity)]
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost
