import Odd.RimeSound

/-! The cases where a small change in rank requires more variation
between neighbouring prices. Keep the fast forward bound, relax the
other two inequalities and pay for the extra directions explicitly. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.Relaxed
open E612.WideWords Fixed
open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Board
open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream
set_option maxHeartbeats 6000000

def flexible : Rates := ⟨51,43,23⟩

def capR (p q w : ℕ) :=
  let n := min (q-p) (q-w)
  51*((p-q)+(w-q)) + 43*((q-p-n)+(q-w-n)) + 23*n

def freeR (a p q w : ℕ) := a*capR p q w + 100*(27*a+fee q) ≤ 100*a*(p+q+w)
instance (a p q w : ℕ) : Decidable (freeR a p q w) := by unfold freeR;infer_instance

def sharpR (T : Board) (a b : ℕ) : Bool :=
  let n := span b
  let x := T.X n
  let y := T.Y n
  let m := ge n x (onesAt n 1) &&& ge n y (onesAt n 1) &&&
    ge n (onesAt n (width b-2)) x &&& ge n (onesAt n (width b-2)) y
  let v := T.V n 0
  let r := T.V n 1
  let u := T.V n (width b)
  blank n (m &&& ge n r (v+onesAt n (51*a/100+1))) &&
  blank n (m &&& ge n v (r+onesAt n (43*a/100+1))) &&
  blank n (m &&& ge n v (u+onesAt n (51*a/100+1))) &&
  blank n (m &&& ge n u (v+onesAt n (43*a/100+1))) &&
  blank n (m &&& ge n u (r+onesAt n (23*a/100+1)))


def SharpR (s : Stream) (a b : ℕ) :=
  (List.range ((width b+127)/128)).all (fun k => sharpR (s.frame b (rows*k)) a b) = true


section
variable {s : Stream} {a b x z : ℕ}
theorem grad9R (h : Good9 s a b) (y : SharpR s a b) (u : 0<x) (v : 0<z)
    (hx : x+1<width b) (hz : z+1<width b) :
    s.val b (x+1) z ≤ s.val b x z + 51*a/100 ∧
    s.val b x z ≤ s.val b (x+1) z + 43*a/100 ∧
    s.val b x z ≤ s.val b x (z+1) + 51*a/100 ∧
    s.val b x (z+1) ≤ s.val b x z + 43*a/100 ∧
    s.val b x (z+1) ≤ s.val b (x+1) z + 23*a/100 := by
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
  have checks : sharpR (s.frame b z) a b = true := by
    simpa only [frame,Nat.mul_div_cancel_left _ (by unfold rows;decide : 0<rows)] using hpage
  simp only [sharpR,Bool.and_eq_true] at checks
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

theorem slopes9R (h : Good9 s a b) (y : SharpR s a b) (u : 0<x) (v : 0<z) :
    (-43 ≤ 100*(s.rate a b (x+1) z - s.rate a b x z) ∧
      100*(s.rate a b (x+1) z - s.rate a b x z) ≤ 51) ∧
    (-43 ≤ 100*(s.rate a b x z - s.rate a b x (z+1)) ∧
      100*(s.rate a b x z - s.rate a b x (z+1)) ≤ 51) ∧
    100*(s.rate a b x (z+1) - s.rate a b (x+1) z) ≤ 23 := by
  by_cases e : x+1<width b ∧ z+1<width b
  · have ha : (0:ℚ)<a := by have := h.low;exact_mod_cast (show 0<a by omega)
    obtain ⟨c,d,f,g,j⟩ := grad9R h y u v e.1 e.2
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

theorem control9R (h : Good9 s a b) (y : SharpR s a b) : Control flexible (s.rate a b) where
  hor u v := (slopes9R h y u v).1
  ver u v := (slopes9R h y u v).2.1
  diag u v := (slopes9R h y u v).2.2
end

section
def batch9R (s : Stream) (a b q lo hi : ℕ) : Bool :=
  (List.range (hi-lo)).all fun offset =>
    let n := offset+lo
    let p := n/36+1
    let w := n%36+1
    decide (freeR a p q w) || decide (¬ allowed a b p q w) || check9 s a b p q w

def Slice9R (s : Stream) (a b q lo hi : ℕ) : Prop :=
  ∀ n, lo≤n → n<hi →
    let p := n/36+1
    let w := n%36+1
    freeR a p q w ∨ ¬allowed a b p q w ∨ check9 s a b p q w = true

variable {s : Stream} {a b q i j k : ℕ}
theorem certify9R (h : batch9R s a b q i j = true) : Slice9R s a b q i j := by
  intro n l r
  have e := List.all_eq_true.mp h (n-i) (List.mem_range.mpr (by omega))
  simp only [show n-i+i=n by omega,Bool.or_eq_true,decide_eq_true_eq] at e
  exact or_assoc.mp e

theorem link9R (h : Slice9R s a b q i j) (t : Slice9R s a b q j k) : Slice9R s a b q i k := by
  intro n l r
  by_cases b : n < j
  · exact h n l b
  exact t n (by omega) r

def Full9R (s : Stream) (a b : ℕ) : Prop :=
  ∀ q, 7 ≤ q → q ≤ 32 → Slice9R s a b q 0 1296

end

section
variable {s : Stream} {a b x z p q w : ℕ}
theorem small9R (ha : 81≤a) (hq : 7≤q) (hp : 0<p) (hw : 0<w) (k : ¬freeR a p q w) :
    p≤36 ∧ q≤32 ∧ w≤36 := by
  by_contra out
  have i : 81*capR p q w + 100*(27*81+fee q) ≤ 100*81*(p+q+w) := by
    unfold capR fee
    dsimp only
    omega
  apply k
  unfold freeR
  linarith only [Nat.mul_le_mul_left a i,Nat.mul_le_mul_right (fee q) ha]

theorem pay9R (h : Good9 s a b) (y : SharpR s a b) (c : Full9R s a b) (f : Row9 a b x z p q w) :
    Paid (s.rate a b) a x (z+p-q) (x+w-q) z p q w := by
  have pl := f.pl
  have wr := f.wr
  have pp := f.pp
  have wp := f.wp
  by_cases easy : freeR a p q w
  · have e : (capR p q w : ℚ) = rate flexible p q w := by
      unfold capR rate flexible
      dsimp only
      push_cast
      rfl
    have k : (a:ℚ)*capR p q w + 100*(27*a+↑(q-9:ℕ)) ≤ 100*a*((p:ℚ)+q+w) := by
      unfold freeR fee at easy
      exact_mod_cast easy
    rw [e] at k
    have j := (control9R h y).jump (L:=z+p-q) (R:=x+w-q)
      ⟨by omega,f.xp,f.zp,by omega⟩ (show z+p-q+q=z+p by omega) (show x+w-q+q=x+w by omega)
    unfold Paid
    linarith only [k,mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℚ) a)]
  obtain ⟨hp,hq,hw⟩ := small9R h.low f.lo pp wp easy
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
theorem claim9R (h : Good9 s a b) (y : SharpR s a b) (c : Full9R s a b) (l : a≤r) (u : r≤b) (hd : d=9*(3*r-1)) :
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
  have t := pay9R h y c (row9 h.toRange9 l u hd run run.live)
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
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.Relaxed
