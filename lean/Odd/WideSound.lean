import Odd.WideGeometry
import Odd.TileSound

/-! General version of GullyMove, GullySlope and TileSound.
The 109 by 109 check is available when the tighter slope test is unsuitable.
Projected and necessary are shared with the narrow checker. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide
open E612.WideWords Fixed
set_option maxHeartbeats 6000000


namespace Stream
open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Board
variable {s : Stream} {a b i x z n : ℕ}

theorem size (h : Good s a b) (x z : ℕ) :
    8*|s.rate a b x z| ≤ max 0 (reach a (degree a) x z-17) := by
  have lo := h.low
  have ha := h.ordered.trans h.high
  have ha' : (0:ℚ)<a := by exact_mod_cast (show 0<a by omega)
  unfold rate
  split
  · rename_i inside
    by_cases nz : s.val b x z = 524288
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
  have l : width b ≤ 8190 := by have := h.high;unfold width;omega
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
end Stream

section
variable {S : Stream} {a b x y z p q w lo len n i r s : ℕ}

theorem compareAt {l r : ℕ} (hi : i<n) (ha : a≤585) (hp : p≤109) (hq : q≤36) (hw : w≤109)
    (e : ¬ flag (ge n (cut n 1048575 r + onesAt n (a*27+fee q))
      (cut n 1048575 l + onesAt n (a*(p+q+w)+1))) i) :
    dig (cut n 1048575 r) i+(a*27+fee q) ≤ dig (cut n 1048575 l) i+a*(p+q+w) := by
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
    (early : lo≤z) (late : z<lo+len) (smallLen : len≤120) (lp : q<lo+p) (sl : 0<lo)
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
  have low : lo≤8190 := by unfold width at hz;omega
  have hk : (if q≤13 then a else b)≤585 := by split <;> omega
  have small : plus a b q+lo ≤ 51000 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hq
    unfold plus;omega
  have small' : minus a b q ≤ 15831 := by unfold minus;omega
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
end

section
variable {s : Stream} {a b x z p q w : ℕ}

def Complete (s : Stream) (a b : ℕ) : Prop :=
  ∀ q, 7 ≤ q → q ≤ 36 → Pass s a b q 0 11881
theorem covered (ha : 193≤a) (c : Complete s a b)
    (t : Scheduled a b p q w) (f : Front a b x z q p w) : check s a b p q w = true := by
  have hp := t.pb
  have hw := t.wb
  have pp := t.pp
  have pw := t.wp
  let n := (p-1)*109+(w-1)
  have e := c q t.lo t.hi n (Nat.zero_le _) (by unfold n;omega)
  dsimp only at e
  rw [show n/109+1=p by unfold n;omega,show n%109+1=w by unfold n;omega] at e
  rcases e with ⟨high,big⟩|u|v|yes
  · have := t.short high;omega
  · exact (u (necessary ha f t.hard)).elim
  · have rev : ¬ cheap a w q p := by
      have e : cap w q p = cap p q w := by unfold cap;omega
      unfold cheap
      rw [e,show w+q+p=p+q+w by omega]
      exact t.hard
    exact (v (necessary ha f.reverse rev)).elim
  exact yes

theorem pays (h : Good s a b) (c : Complete s a b)
    (t : Scheduled a b p q w) (f : Front a b x z q p w) :
    Paid (s.rate a b) a x (z+p-q) (x+w-q) z p q w := by
  have e := covered h.low c t f
  simp only [check,Bool.and_eq_true] at e
  rcases projected f h.low h.ordered with ⟨hc,hp,hz⟩ | ⟨l,u⟩
  · have g := e.1
    rw [ite_eq_left ⟨hc,hp⟩] at g
    exact transfer h f (by omega) (by omega) (by decide) (by omega) (by omega) g
  let m := start a b p q w
  let n := stop a b p q w+1-m
  let i := (z-m)/120
  have v : first a b p q w ≤ m := by
    have w := (live f).2.2.2.2.2.1
    have hh := lower f h.low
    unfold m start
    dsimp only
    split_ifs <;> omega
  have firstPos : 0<first a b p q w ∧ q<first a b p q w+p := by unfold first;omega
  have r : i<(n+119)/120 := by unfold i n m;omega
  have pass := List.all_eq_true.mp e.2 i (List.mem_range.mpr r)
  exact transfer h f (lo:=m+i*120) (len:=min 120 (n-i*120))
    (by unfold i m;omega) (by unfold i n m;omega)
    (by omega) (by omega) (by omega) pass

theorem block (h : Good s a b) (c : Complete s a b) : Block a b (s.rate a b) := by
  apply (leaders_iff h.low h.ordered).mpr
  refine ⟨Stream.smooth h,Stream.size h,?_⟩
  intro p q w x z t u tight _
  exact pays h c t ((tight_iff t u).mp tight)
end

open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Board

section
variable {s : Stream} {a b x z : ℕ}
def sharp (T : Board) (a b : ℕ) : Bool :=
  let n := span b
  let x := T.X n
  let y := T.Y n
  let m := ge n x (onesAt n 1) &&& ge n y (onesAt n 1) &&&
    ge n (onesAt n (width b-2)) x &&& ge n (onesAt n (width b-2)) y
  let v := T.V n 0
  let r := T.V n 1
  let u := T.V n (width b)
  blank n (m &&& ge n r (v+onesAt n (51*a/100+1))) &&
  blank n (m &&& ge n v (r+onesAt n (12*a/100+1))) &&
  blank n (m &&& ge n v (u+onesAt n (51*a/100+1))) &&
  blank n (m &&& ge n u (v+onesAt n (12*a/100+1))) &&
  blank n (m &&& ge n u (r+onesAt n (8*a/100+1)))


def Sharp (s : Stream) (a b : ℕ) :=
  (List.range ((width b+127)/128)).all (fun k => sharp (s.frame b (rows*k)) a b) = true

theorem gradient (h : Good s a b) (y : Sharp s a b) (u : 0<x) (v : 0<z)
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

theorem slopes (h : Good s a b) (y : Sharp s a b) (u : 0<x) (v : 0<z) :
    (-12 ≤ 100*(s.rate a b (x+1) z - s.rate a b x z) ∧
      100*(s.rate a b (x+1) z - s.rate a b x z) ≤ 51) ∧
    (-12 ≤ 100*(s.rate a b x z - s.rate a b x (z+1)) ∧
      100*(s.rate a b x z - s.rate a b x (z+1)) ≤ 51) ∧
    100*(s.rate a b x (z+1) - s.rate a b (x+1) z) ≤ 8 := by
  by_cases e : x+1<width b ∧ z+1<width b
  · have ha : (0:ℚ)<a := by have := h.low;exact_mod_cast (show 0<a by omega)
    obtain ⟨c,d,f,g,j⟩ := gradient h y u v e.1 e.2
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
  rw [zeroAt h (x:=x+1) (z:=z) (by omega),zeroAt h (x:=x) (z:=z) (by omega),
    zeroAt h (x:=x) (z:=z+1) (by omega)]
  norm_num

theorem control (h : Good s a b) (y : Sharp s a b) : Control rates (s.rate a b) where
  hor u v := (slopes h y u v).1
  ver u v := (slopes h y u v).2.1
  diag u v := (slopes h y u v).2.2
end

section
variable {s : Stream} {a b p q w z x : ℕ}
theorem selected (ha : 193≤a) (c : Full s a b)
    (t : Scheduled a b p q w) (f : Front a b x z q p w)
    (k : ¬free a p q w) : check s a b p q w = true := by
  obtain ⟨hp,hw⟩ := small ha t k
  have pp := t.pp
  have pw := t.wp
  let n := (p-1)*36+(w-1)
  have e := c q t.lo t.hi n (Nat.zero_le _) (by unfold n;omega)
  dsimp only at e
  rw [show n/36+1=p by unfold n;omega,show n%36+1=w by unfold n;omega] at e
  rcases e with ⟨high,big⟩|easy|u|v|yes
  · have := t.short high;omega
  · exact (k easy).elim
  · exact (u (necessary ha f t.hard)).elim
  · exact (v (necessary ha f.reverse (swap_schedule t).hard)).elim
  exact yes

theorem pay (h : Good s a b) (c : Full s a b)
    (t : Scheduled a b p q w) (f : Front a b x z q p w)
    (k : ¬free a p q w) :
    Paid (s.rate a b) a x (z+p-q) (x+w-q) z p q w := by
  have e := selected h.low c t f k
  simp only [check,Bool.and_eq_true] at e
  rcases projected f h.low h.ordered with ⟨hc,hp,hz⟩ | ⟨l,u⟩
  · have g := e.1
    rw [ite_eq_left ⟨hc,hp⟩] at g
    exact transfer h f (by omega) (by omega) (by decide) (by omega) (by omega) g
  let m := start a b p q w
  let n := stop a b p q w+1-m
  let i := (z-m)/120
  have v : first a b p q w ≤ m := by
    have w := (live f).2.2.2.2.2.1
    have hh := lower f h.low
    unfold m start
    dsimp only
    split_ifs <;> omega
  have firstPos : 0<first a b p q w ∧ q<first a b p q w+p := by unfold first;omega
  have r : i<(n+119)/120 := by unfold i n m;omega
  have pass := List.all_eq_true.mp e.2 i (List.mem_range.mpr r)
  exact transfer h f (lo:=m+i*120) (len:=min 120 (n-i*120))
    (by unfold i m;omega) (by unfold i n m;omega)
    (by omega) (by omega) (by omega) pass
theorem pointwise (h : Good s a b) (c : Full s a b) (t : Scheduled a b p q w)
    (k : ¬free a p q w) (v : Active a b p q w x z) :
    changeAt (average (s.rate a b)) p q w x z ≤ budget a p q w := by
  have f := (tight_iff t v.1).mp v.2
  have kr : ¬free a w q p := by
    unfold free
    rw [same (w:=w) (p:=p),show w+q+p=p+q+w by omega]
    exact k
  have ha : 0<a := by have := h.low;omega
  have i := (paid_iff ha).mp (pay h c t f k)
  have j := (paid_iff ha).mp (pay h c (swap_schedule t) f.reverse kr)
  unfold budget changeAt at i j ⊢
  unfold average
  linarith only [i,j]

theorem plan (h : Good s a b) (y : Sharp s a b) (c : Full s a b) :
    HalfPlan a b rates (average (s.rate a b)) := by
  refine ⟨(standard_control (Stream.smooth h)).avg.smooth,
    (control h y).avg,avg_swap _,?_,?_⟩
  · intro x z
    have flipR : reach a (degree a) z x = reach a (degree a) x z := by
      unfold reach
      rw [show 14*(a:ℚ)-9-z-x=14*(a:ℚ)-9-x-z by ring,
        show ((degree a:ℚ)-2*z-x)/2=((degree a:ℚ)-x-2*z)/2 by ring,
        show ((degree a:ℚ)-z-2*x)/2=((degree a:ℚ)-2*x-z)/2 by ring,min_comm]
      simp [min_comm]
    have m := Stream.size h z x
    rw [flipR] at m
    unfold average
    rw [abs_div,abs_of_pos (by norm_num : (0:ℚ)<2)]
    linarith only [m,Stream.size h x z,abs_sub (s.rate a b x z) (s.rate a b z x)]
  intro p q w z l u t _ k e _
  refine ⟨_,coverage a e.left.1.rhs.le ?_⟩
  intro i li hi
  have iu : i≤u := by unfold stopAt at hi;split at hi <;> omega
  exact pointwise h c t (costly h.low k) (e.mem.mpr ⟨li,iu⟩)
end
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide
