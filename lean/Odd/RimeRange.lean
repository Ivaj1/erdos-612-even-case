import Odd.RimeCode

/-! Necessary inequalities for the two live cuts of a six-layer path.
For fixed p,q,w, the same interval of rows covers all ranks in [a,b]. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North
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

/-- The additive fee can be absorbed outside the small direction box. -/
theorem small9 (ha : 81≤a) (hq : 7≤q) (hp : 0<p) (hw : 0<w) (k : ¬free a p q w) :
    p≤36 ∧ q≤28 ∧ w≤36 := by
  by_contra out
  have i : 81*Tile.cost p q w + 100*(27*81+fee q) ≤ 100*81*(p+q+w) := by
    unfold Tile.cost fee
    dsimp only
    omega
  apply k
  unfold free
  linarith only [Nat.mul_le_mul_left a i,Nat.mul_le_mul_right (fee q) ha]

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
  have := h.short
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
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North
