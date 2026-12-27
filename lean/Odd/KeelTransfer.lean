import Odd.KeelCycle
import Odd.KeelLow
import Odd.RimeExtra

/-! A strip at one fixed rank, with both actual palette pivots retained.
The page and slope arguments follow the generic Wide and Rime proofs. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.KeelGrid
open E612.WideWords Fixed
open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Board
open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream
def bound12 (n a V bound co : Nat) : Bool :=
  blank n (ge n V (onesAt n 524289) &&&
    ge n (V*12+co*a) (onesAt n (12*524288+bound*a+1))) &&
  blank n (ge n (onesAt n 524287) V &&&
    ge n (onesAt n (12*524288)+co*a) (V*12+onesAt n (bound*a+1)))
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096

section
variable {n a i : ℕ} {T : Board}
theorem limit12 {co m : ℕ} {f : ℕ → ℕ} (h : bound12 n a (T.V n 0) m co = true)
    (u : Has n co f) (hm : m≤16380) (hf : ∀ j<n, f j≤32764)
    (ha : a≤585) (hi : i<n) (nz : dig (T.V n 0) i ≠ 524288) :
    12*delta (dig (T.V n 0) i) + f i*a ≤ m*a := by
  have bnd := Nat.mul_le_mul hm ha
  simp only [bound12,Bool.and_eq_true] at h
  have low := erased h.1 hi
  have high := erased h.2 hi
  rw [flag_and,flag_ge (T.hV _ _) (flag_const _ _)
    (by intro j hj;have := T.bV 0 hj;unfold H;omega) (by intros;decide) hi,
    flag_ge (((T.hV _ _).mul 12).add (u.mul a)) (flag_const _ _)
      (by intro j hj;have := Nat.mul_le_mul (hf j hj) ha;have := T.bV 0 hj;unfold H;omega)
      (by intros;unfold H;omega) hi] at low
  rw [flag_and,flag_ge (flag_const _ _) (T.hV _ _) (by intros;decide)
    (by intro j hj;have := T.bV 0 hj;unfold H;omega) hi,
    flag_ge ((flag_const _ _).add (u.mul a)) (((T.hV _ _).mul 12).add (flag_const _ _))
      (by intro j hj;have := Nat.mul_le_mul (hf j hj) ha;unfold H;omega)
      (by intro j hj;have := T.bV 0 hj;unfold H;omega) hi] at high
  unfold delta
  omega

end
def walls (T : Board) (a b : ℕ) : Bool :=
  let n := span b
  let x := T.X n
  let y := T.Y n
  let v := T.V n 0
  bound12 n a v (28*a-44) ((x+y)*2) &&
  bound12 n a v (27*a-35) (x*2+y) &&
  bound12 n a v (27*a-35) (x+y*2)

def testPage (s : Stream) (a b k : ℕ) :=
  let T := s.frame b (rows*k)
  valid T b && walls T a b && grad T a b

def pages (s : Stream) (a b : ℕ) :=
  (List.range ((width b+127)/128)).all (testPage s a b)

structure Range9 (a b : ℕ) : Prop where
  low : 42 ≤ a
  ordered : a ≤ b
  high : b ≤ 80
  short : b ≤ a + 2
  fixed : a=b

section
variable {a b i x z n : ℕ}
theorem span9 (h : Range9 a b) : span b < B := by
  have := h.high
  unfold span width rows B
  omega

theorem pos9 (bounds : Range9 a b) (ok : grid b = true) (hx : x<width b) (hz : z < rows) :
    dig ((axes b).X (span b)) (x+width b*z)=x ∧ dig ((axes b).Y (span b)) (x+width b*z)=z := by
  have w : width b ≤ 8190 := by have := bounds.high;unfold width;omega
  have ix := position hx hz
  simp only [grid,Bool.and_eq_true,beq_iff_eq] at ok
  have h := erased ok.2 ix
  rw [flag_ge ((axes b).hX _) (flag_const _ _) (by intro j hj;have := (axes b).bX hj;unfold H;omega)
    (by intro j hj;unfold H;omega) ix] at h
  have g := (((axes b).hX (span b)).add (((axes b).hY _).mul (width b))).get
    (by intro j hj;have := Nat.mul_le_mul ((axes b).bY hj) w;have := (axes b).bX hj;unfold B;omega) ix
  rw [ok.1,←pack_stairs,dig_pack (fun j hj => lt_trans hj (span9 bounds)) ix] at g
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


theorem axes9 (h : Range9 a b) (ok : grid b = true)
    (hi : x+width b*z<n) (hx : x<width b) (hz : z < rows) :
    dig ((axes b).X n) (x+width b*z) = x ∧ dig ((axes b).Y n) (x+width b*z) = z := by
  have hc : x+width b*z+0 < span b := position hx hz
  have d := slice (x:=(axes b).xs) (by decide : 8191<B) hi hc
  have f := slice (x:=(axes b).ys) (by decide : 8191<B) hi hc
  simpa [X,Y,shift] using And.intro (d.trans (pos9 h ok hx hz).1) (f.trans (pos9 h ok hx hz).2)
end

section
variable {s : Stream} {a b x z : ℕ}

structure Good9 (s : Stream) (a b : ℕ) : Prop extends Range9 a b where
  axisOK : grid b = true
  pageOK : pages s a b = true

theorem pageGood (h : Good9 s a b) (hz : z<width b) :
    (valid (s.frame b z) b = true ∧ walls (s.frame b z) a b = true) ∧
    grad (s.frame b z) a b = true := by
  have c := List.all_eq_true.mp h.pageOK (z/rows)
    (List.mem_range.mpr (by unfold rows;omega))
  simpa only [testPage,Bool.and_eq_true,frame,Nat.mul_div_cancel_left _ (by unfold rows;decide : 0<rows)] using c

theorem grid9 (h : Good9 s a b) (hx : x<width b) (hz : z<width b) :
    dig ((s.frame b z).X (span b)) (lane b x z)=x ∧
    dig ((s.frame b z).Y (span b)) (lane b x z)=z := by
  have ix := inside (z:=z) hx
  have hr : z%rows < rows := Nat.mod_lt _ (by unfold rows;decide)
  obtain ⟨dx,dy⟩ := pos9 h.toRange9 h.axisOK hx hr
  refine ⟨dx,?_⟩
  have wz : width b ≤ 8190 := by have := h.high;unfold width;omega
  have e := Nat.mod_add_div z rows
  have u := (((axes b).hY (span b)).add (flag_const _ (rows*(z/rows)))).get
    (by intro j hj;have := (axes b).bY hj;unfold B;omega) ix
  rw [show dig ((axes b).Y (span b)) (lane b x z)=z%rows from dy,e] at u
  change dig (cut (span b) 8191 ((axes b).Y (span b) + onesAt (span b) (rows*(z/rows)))) _ = _
  rw [cut,dig_and,(Has.const _ 8191).get (by intros;decide) ix,u,show 8191=2^13-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

theorem mark9 (h : Good9 s a b) (u : 0<x) (v : 0<z) (l : lit b (degree b) x z) :
    (s.atCell b x z).testBit 26 = true := by
  have bnd := h.high
  unfold lit degree at l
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
  obtain ⟨dx,dy⟩ := grid9 h hx hz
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
theorem size9 (h : Good9 s a b) (x z : ℕ) :
    6*|s.rate a b x z| ≤ max 0 (reach a (degree a) x z-13) := by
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
    obtain ⟨dx,dy⟩ := grid9 h inside.1 inside.2
    have hh := (pageGood h inside.2).1.2
    have pr := Stream.price (z:=z) s inside.1
    rw [←pr] at nz
    simp only [walls,Bool.and_eq_true] at hh
    have t := limit12 hh.1.1 (((T.hX _).add (T.hY _)).mul 2) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) (by omega) ix nz
    have l := limit12 hh.1.2 (((T.hX _).mul 2).add (T.hY _)) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) (by omega) ix nz
    have r := limit12 hh.2 ((T.hX _).add ((T.hY _).mul 2)) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) (by omega) ix nz
    rw [dx,dy,pr] at t l r
    have t' : (12:ℚ)*delta (s.val b x z)+((x:ℚ)+z)*2*a ≤ ((28*a-44:ℕ):ℚ)*a :=
      by exact_mod_cast t
    have l' : (12:ℚ)*delta (s.val b x z)+((x:ℚ)*2+z)*a ≤ ((27*a-35:ℕ):ℚ)*a :=
      by exact_mod_cast l
    have r' : (12:ℚ)*delta (s.val b x z)+((x:ℚ)+z*2)*a ≤ ((27*a-35:ℕ):ℚ)*a :=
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

theorem zero9 (h : Good9 s a b) (e : width b ≤ x+z+1) : s.rate a b x z = 0 := by
  have ha := h.ordered
  have hx : (14:ℚ)*a ≤ (x:ℚ)+z+1 := by
    exact_mod_cast (show 14*a ≤ x+z+1 by unfold width at e;omega)
  have r : reach a (degree a) x z ≤ 13 :=
    (min_le_left _ _).trans (by linarith)
  have k := size9 h x z
  rw [max_eq_left (by linarith)] at k
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))

end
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
def roof (b p q w : ℕ) := 14*b+q-(10+max p w)
def highD (a b p q w : ℕ) :=
  let A := plus a b q
  let B := minus a b q
  let m := p+w
  let h := A+roof b p q w-B
  if m<q then min h (q*(A-B)/(q-m)) else h
def allowed (a b p q w : ℕ) :=
  13<q ∨ (28≤p+q+w ∧ q*roof b p q w ≤ (p+w)*(plus a b q+roof b p q w-minus a b q))
instance (a b p q w : ℕ) : Decidable (allowed a b p q w) := by unfold allowed;infer_instance
def first9 (a b p q w : ℕ) :=
  max (max 1 (q+1-p)) (minus a b q - (plus a b q + (p-q)*highD a b p q w/q))
def last9 (a b p q w : ℕ) := min (width b-1) (highD a b p q w*w/q)

def stripe (s : Stream) (a b p q w lo len : ℕ) : Bool :=
  let n := len*width b
  let A := axes b
  let i := A.X n
  let j := A.Y n
  let l := s.read b 0 (lo+p-q)
  let r := s.read b (width b+w-q) (lo-1)
  let den := i+j+onesAt n (plus a b q+lo)
  let k := minus a b q
  let bad := (l &&& r &&&
    ge n (den*p) (i*q+onesAt n (k*p)) &&&
    ge n (den*w) (j*q+onesAt n (k*w+lo*q)) &&&
    ge n (cut n 1048575 r+onesAt n (a*27+fee q))
      (cut n 1048575 l+onesAt n (a*(p+q+w)+1)))

  blank n bad ||
    blank n (bad &&& E612.Odd.Keel.Low.contact n i j 0 lo a p q &&& E612.Odd.Keel.Low.contact n j i lo 0 a w q)
def check9 (s : Stream) (a b p q w : ℕ) :=
  let lo := first9 a b p q w
  let h := last9 a b p q w+1-lo
  (List.range ((h+119)/120)).all fun k =>
    stripe s a b p q w (lo+k*120) (min 120 (h-k*120))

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
set_option maxHeartbeats 5000000
variable {a b x z p q w L R r d y : ℕ}

def denN (a b x z q : ℕ) := plus a b q + x + z - minus a b q

structure Row9 (a b x z p q w : ℕ) : Prop where
  xp : 0<x
  zp : 0<z
  pp : 0<p
  wp : 0<w
  lo : 7≤q
  pl : q<z+p
  wr : q<x+w
  ll : lit b (degree b) x (z+p-q)
  rr : lit b (degree b) (x+w-q) z
  pos : 0<denN a b x z q
  left : q*x ≤ denN a b x z q*p
  right : q*z ≤ denN a b x z q*w

theorem row9 (h : Range9 a b) (l : a≤r) (u : r≤b) (hd : d=9*(3*r-1))
    (f : Strip.Run r d L x y z R p q w) (live : 0<L ∧ 0<x ∧ 0<z ∧ 0<R) :
    Row9 a b x z p q w := by
  have eq := f.eq
  have ha := h.low
  have inc := f.incoming
  have out := f.outgoing
  unfold lit at inc out
  have hl := f.left
  have hr := f.right
  have le : 7≤q := by
    have g : y ≤ 2*r*q := le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) f.two) f.last
    by_contra! no
    have := Nat.mul_le_mul_left (2*r) (show q ≤ 6 by omega)
    omega
  have k : 2*r*q ≤ y+denN a b x z q := by
    unfold denN plus minus
    split_ifs with e
    · have t := Nat.mul_le_mul_left (2*(r-a)) e
      rw [Nat.mul_sub,Nat.sub_mul] at t
      omega
    · have t := Nat.mul_le_mul_left (2*(b-r)) (show 14 ≤ q by omega)
      rw [Nat.mul_sub,Nat.sub_mul _ _ q] at t
      have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 u)
      omega
  have e₁ := f.one
  rw [mul_right_comm (2*r)] at e₁
  have e₂ := f.two
  have a₁ : q*x ≤ denN a b x z q*p := by
    have := Nat.mul_le_mul_right p k
    rw [add_mul] at this
    rw [Nat.mul_comm q]
    omega
  have a₂ : q*z ≤ denN a b x z q*w := by
    have := Nat.mul_le_mul_right w k
    rw [add_mul] at this
    rw [Nat.mul_comm q]
    omega
  obtain ⟨l₁,l₂,l₃,l₄⟩ := live
  have nz : 0 < denN a b x z q := by
    by_contra! no
    rw [show denN a b x z q=0 by omega,zero_mul] at a₁
    exact (Nat.not_lt.mpr a₁) (Nat.mul_pos f.mid l₂)
  exact ⟨l₂,l₃,f.prev,f.last,le,by omega,by omega,by unfold lit degree; omega,by unfold lit degree; omega,nz,a₁,a₂⟩

theorem sum9 (f : Row9 a b x z p q w) :
    denN a b x z q + minus a b q = plus a b q + (x+z) := by
  have := f.pos
  unfold denN at *
  omega

theorem total9 (f : Row9 a b x z p q w) : q*(x+z) ≤ (p+w)*denN a b x z q := by
  rw [Nat.mul_add,Nat.mul_comm (p+w),Nat.mul_add]
  exact Nat.add_le_add f.left f.right

theorem roof9 (f : Row9 a b x z p q w) : x+z ≤ roof b p q w := by
  have := f.ll.1
  have := f.rr.1
  unfold roof
  omega

private theorem floor9 {m M : ℕ} (h : Range9 a b) (l : 7≤q) (u : q≤13) (g : M≤14*b+q)
    (v : 0<M) (e : q*M ≤ m*(plus a b q+M-minus a b q)) : 28 ≤ m + q := by
  by_contra! no
  have := Nat.mul_le_mul_right (plus a b q+M-minus a b q) (show m≤27-q by omega)
  have t := e.trans this
  have := h.fixed
  have := h.low
  interval_cases q <;> norm_num [plus,minus] at t <;> omega

theorem allowed9 (h : Range9 a b) (f : Row9 a b x z p q w) : allowed a b p q w := by
  unfold allowed
  by_cases k : 13 < q
  · exact .inl k
  right
  have l := f.lo
  have hl := h.low
  have js := sum9 f
  have se := total9 f
  have gh := roof9 f
  have pos := f.xp
  have gap : plus a b q < minus a b q := by
    unfold plus minus
    rw [ite_eq_left (by omega : q≤13)]
    by_cases e : q = 13
    · subst q;omega
    have := Nat.mul_le_mul_left (2*a) (show q ≤ 12 by omega)
    omega
  have ml : q ≤ p+w := by
    by_contra! no
    have := se.trans (Nat.mul_le_mul_right _ no.le)
    exact (Nat.not_lt.mpr this) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have e := Nat.mul_le_mul_right (roof b p q w-(x+z)) ml
  have t := Nat.add_le_add se e
  rw [← Nat.mul_add,← Nat.mul_add,Nat.add_sub_of_le gh,
    show denN a b x z q + (roof b p q w-(x+z)) =
      plus a b q+roof b p q w-minus a b q by omega] at t
  exact ⟨by have := floor9 h l (by omega) (by unfold roof;omega) (by omega) t;omega,t⟩

theorem upper9 (f : Row9 a b x z p q w) : denN a b x z q ≤ highD a b p q w := by
  have s := sum9 f
  have t := total9 f
  have := roof9 f
  unfold highD
  dsimp only
  split_ifs with k
  · refine le_min (by omega) ?_
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_sub,Nat.mul_sub,
        Nat.mul_comm _ q,Nat.mul_comm _ (p+w)]
    have eq := congrArg (q*·) s
    rw [Nat.mul_add,Nat.mul_add] at eq
    omega
  omega

theorem bounds9 (f : Row9 a b x z p q w) :
    first9 a b p q w ≤ z ∧ z ≤ last9 a b p q w := by
  have hg := f.lo
  have up := upper9 f
  have k := sum9 f
  have pl := f.pl
  have nz := f.zp
  have rr := f.rr.1
  constructor
  · unfold first9
    refine max_le (by omega) ?_
    have v : minus a b q-(plus a b q+z) ≤ (p-q)*highD a b p q w/q := by
      rw [Nat.le_div_iff_mul_le (by omega),Nat.sub_mul,Nat.add_mul]
      apply le_trans _ (Nat.mul_le_mul_left _ up)
      rw [Nat.sub_mul,Nat.mul_comm p,Nat.mul_comm q]
      have eq := congrArg (·*q) k
      simp only [Nat.add_mul] at eq
      have l := f.left
      rw [Nat.mul_comm q] at l
      omega
    omega
  · unfold last9
    refine le_min (by unfold width;omega) ?_
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm z]
    exact f.right.trans (Nat.mul_le_mul_right _ up)

end
/-! For each concrete index the reciprocal rounding in the hint is
irrelevant. If the hint exceeds the number of occupied classes then
the first comparison accepts. Otherwise the pivot proves the second. -/

def onContact (n x z u v a p q : Nat) :=
  if p ≤ q then
    let t := E612.Odd.Keel.Low.guess n x u p
    ge n (t*p) (x+onesAt n (u+p)) |||
    ge n (z+onesAt n (v+plus a a q)) (t*(q-p)+onesAt n (minus a a q))
  else ones n*H

theorem contactFlag {n i a p q x z u v X Z : ℕ} {f g : ℕ → ℕ}
    (hi : i<n) (e : Has n X f) (d : Has n Z g)
    (ef : ∀ j<n, f j≤8191) (dg : ∀ j<n, g j≤8191)
    (ex : f i+u=x) (ez : g i+v=z)
    (hu : u≤8190) (hv : v≤8190) (ha : a≤80) (hp : p≤109) (hq : q≤36)
    (c : ∃ m ≤ 2*a, x ≤ m*p ∧ x + (q-p)*m + minus a a q ≤ x+z+plus a a q ∨ q<p) :
    flag (E612.Odd.Keel.Low.contact n X Z u v a p q) i := by
  change flag (onContact n X Z u v a p q) i
  unfold onContact
  split
  · rename_i pq
    let t := E612.Odd.Keel.Low.guess n X u p
    have th : Has n t (dig t) := has_cut _ _ (by decide : 2047<B)
    have ts : ∀ j<n, dig t j≤2047 := fun _ h => cut_le _ (by decide : 2047<B) h
    have h1 : plus a a q ≤ 5800 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hq
      simp only [plus,ite_self];omega
    have h2 : minus a a q ≤ 2300 := by simp only [minus,ite_self];omega
    have mask (x y : ℕ) : flag (x ||| y) i ↔ flag x i ∨ flag y i := by simp [flag]
    rw [mask, flag_ge (th.mul p) (e.add (flag_const _ _))
      (by intro j hj;have := Nat.mul_le_mul (ts j hj) hp;unfold H;omega)
      (by intro j hj;have := ef j hj;unfold H;omega) hi,
      flag_ge (d.add (flag_const _ _)) ((th.mul (q-p)).add (flag_const _ _))
      (by intro j hj;have := dg j hj;unfold H;omega)
      (by intro j hj;have := Nat.mul_le_mul (ts j hj) (Nat.sub_le q p |>.trans hq);unfold H;omega) hi]
    obtain ⟨m,hm,c⟩ := c
    rcases c with ⟨xl,zl⟩|impossible
    · by_cases small : dig t i ≤ m
      · right; have := Nat.mul_le_mul_left (q-p) small
        rw [Nat.mul_comm (q-p)] at this
        omega
      left
      have := Nat.mul_le_mul_right p (show m+1≤dig t i by omega)
      rw [Nat.succ_mul] at this
      omega
    omega
  exact flag_mask hi

def HasCut (a x z p q : ℕ) :=
  ∃ m ≤ 2*a, x ≤ m*p ∧ x+(q-p)*m+minus a a q ≤ x+z+plus a a q ∨ q<p

theorem useContact {a d x y z p q : ℕ} (ha : 42≤a) (hd : d=9*(3*a-1))
    (f : x+y+z=d+q) (ct : E612.Odd.Cross.Strip.Keel.Contact a x y p q) :
    HasCut a x z p q := by
  obtain ⟨m,hm,xm,hh⟩ := ct
  refine ⟨m,hm,?_⟩
  by_cases e : q<p
  · exact .inr e
  left
  refine ⟨xm,?_⟩
  simp only [plus,minus,ite_self,Nat.sub_mul]
  rw [Nat.sub_mul] at hh
  have := Nat.mul_le_mul_right q hm
  have := Nat.mul_le_mul_right m (le_of_not_gt e)
  have eq : m*q = q*m := Nat.mul_comm _ _
  have eq' : m*p = p*m := Nat.mul_comm _ _
  omega
section
variable {S : Stream} {a b x y z p q w lo len n i r s : ℕ}

theorem transfer9 (h : Good9 S a b) (f : Row9 a b x z p q w)
    (cx : HasCut a x z p q) (cz : HasCut a z x w q)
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
  have lc := contactFlag ix (T.hX _) (T.hY _) (fun _ j => T.bX j) (fun _ j => T.bY j)
    (u:=0) (v:=lo) (by rw [dx,Nat.add_zero]) (by rw [dy,yz]) (by decide) low (h.ordered.trans h.high) hp hq cx
  have rc := contactFlag ix (T.hY _) (T.hX _) (fun _ j => T.bY j) (fun _ j => T.bX j)
    (u:=lo) (v:=0) (by rw [dy,yz]) (by rw [dx,Nat.add_zero]) low (by decide) (h.ordered.trans h.high) hw hq cz
  have ok := compareAt (l:=S.read b 0 (lo+p-q)) (r:=S.read b (width b+w-q) (lo-1))
    ix ha hp hq hw (by
      intro bad
      have base := flag_and.mpr ⟨flag_and.mpr ⟨flag_and.mpr ⟨flag_and.mpr ⟨ls,rs⟩,left⟩,right⟩,bad⟩
      simp only [stripe,Bool.or_eq_true] at e
      rcases e with clear|clear
      · exact erased clear ix base
      exact erased clear ix (flag_and.mpr ⟨flag_and.mpr ⟨base,lc⟩,rc⟩))
  rw [Stream.readPrice ix li,Stream.readPrice ix ri] at ok
  exact refund (by omega) hx hl hr hz ok
end

section
variable {s : Stream} {a b x z p q w : ℕ}
theorem small9R (ha : 42≤a) (hq : 7≤q) (hp : 0<p) (hw : 0<w) (k : ¬freeR a p q w) :
    p≤36 ∧ q≤32 ∧ w≤36 := by
  by_contra out
  have i : 42*capR p q w + 100*(27*42+fee q) ≤ 100*42*(p+q+w) := by
    unfold capR fee
    dsimp only
    omega
  apply k
  unfold freeR
  linarith only [Nat.mul_le_mul_left a i,Nat.mul_le_mul_right (fee q) ha]

theorem pay9R (h : Good9 s a b) (y : SharpR s a b) (c : Full9R s a b) (f : Row9 a b x z p q w)
    (cx : HasCut a x z p q) (cz : HasCut a z x w q) :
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
  exact transfer9 h f cx cz (lo:=m+i*120) (len:=min 120 (n-i*120))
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
  have high := h.high
  have same := h.fixed
  refine E612.Odd.Cross.Strip.Keel.claim (F:=liftPrice G r) ⟨by omega,by omega,hd,?_,?_⟩
  · intro x L
    have ad : (degree a:ℚ) ≤ d := by exact_mod_cast (show degree a ≤ d by unfold degree;omega)
    have f : reach a (degree a) x L ≤ reach r d x L := by
      unfold reach
      exact min_le_min (by linarith) (min_le_min (by linarith) (by linarith))
    have upper := (size9 h x L).trans (max_le_max le_rfl (sub_le_sub_right f 13))
    unfold liftPrice E612.Odd.Cross.Strip.Keel.reserve
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((r:ℚ)+1)*r)]
    unfold G
    linarith only [mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ ((r:ℚ)+1)*r)]
  intro L x mid z R p q w run ct
  have ar' : a=r := by omega
  have left : HasCut a x z p q := by rw [ar'];exact useContact (by omega) hd run.eq ct.1
  have right : HasCut a z x w q := by
    rw [ar']
    exact useContact (y:=mid) (by omega) hd (by have := run.eq;omega) ct.2
  have t := pay9R h y c (row9 h.toRange9 l u hd run run.live) left right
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
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.KeelGrid
