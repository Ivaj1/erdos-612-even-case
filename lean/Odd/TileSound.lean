import Odd.TileRates
import Odd.TileCover

/-! Use the same two packed arrays of parallel price windows for all
aligned subqueries. The two orientations certify the averaged price
without storing a second stream or computing a trusted transpose. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile
open Fixed
set_option maxHeartbeats 4200000
variable {s : Stream} {a b p q w z x : ℕ}

/-- A direction outside the test square is covered by the new rates. -/
theorem small (ha : 193 ≤ a) (t : Scheduled a b p q w) (k : ¬free a p q w) :
    p≤36 ∧ w≤36 := by
  have hq := t.hi
  by_cases h : 14≤q
  · have e := t.short h;omega
  have pp := t.pp
  have wp := t.wp
  have lo := t.lo
  by_contra out
  have i : cost p q w + 2700 + 15 ≤ 100*(p+q+w) := by unfold cost;dsimp;omega
  have j : 100 * fee q ≤ 15*a := by unfold fee;omega
  apply k
  unfold free
  linarith only [Nat.mul_le_mul_left a i,j]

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
  let i := (z-m)/240
  have v : first a b p q w ≤ m := by
    have w := (live f).2.2.2.2.2.1
    have hh := lower f h.low
    unfold m start
    dsimp only
    split_ifs <;> omega
  have firstPos : 0<first a b p q w ∧ q<first a b p q w+p := by unfold first;omega
  have r : i<(n+239)/240 := by unfold i n m;omega
  have pass := List.all_eq_true.mp e.2 i (List.mem_range.mpr r)
  exact transfer h f (lo:=m+i*240) (len:=min 240 (n-i*240))
    (by unfold i m;omega) (by unfold i n m;omega)
    (by omega) (by omega) (by omega) pass

theorem costly (ha : 193≤a) (g : 100*budget a p q w < rate rates p q w) :
    ¬free a p q w := by
  intro k
  have e : (cost p q w : ℚ) = rate rates p q w := by
    unfold cost rate rates
    dsimp only
    push_cast
    rfl
  have k' : (a:ℚ)*cost p q w + 100*(27*a+↑(q-9:ℕ)) ≤ 100*a*((p:ℚ)+q+w) := by
    unfold free fee at k
    exact_mod_cast k
  rw [e] at k'
  have pa : (0:ℚ)<a := by exact_mod_cast (show 0<a by omega)
  unfold budget at g
  have m := mul_lt_mul_of_pos_left g pa
  rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ pa.ne'] at m
  linarith only [k',m]

theorem same : cost w q p = cost p q w := by unfold cost;dsimp;omega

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

end E612.Odd.Cross.Strip.Slab.Gully.Tile
