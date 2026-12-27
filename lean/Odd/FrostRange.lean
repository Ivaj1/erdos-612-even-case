import Odd.FrostCode

/-! Necessary inequalities for the two live cuts of a six-layer path.
For fixed p,q,w, the same interval of rows covers all ranks in [a,b]. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost
set_option maxHeartbeats 5000000
variable {a b x z p q w L R r d y : ℕ}

structure Row8 (a b x z p q w : ℕ) : Prop where
  xp : 0<x
  zp : 0<z
  pp : 0<p
  wp : 0<w
  lo : 6≤q
  pl : q<z+p
  wr : q<x+w
  ll : x+(z+p-q)+5 ≤ 12*b
  rr : (x+w-q)+z+5 ≤ 12*b
  pos : 0<den8 a b x z q
  left : q*x ≤ den8 a b x z q*p
  right : q*z ≤ den8 a b x z q*w

theorem row8 (h : Range8 a b) (l : a≤r) (u : r≤b) (hd : d=8*(3*r-1))
    (f : Cross.Run r d L x y z R p q w) (live : 0<L ∧ 0<x ∧ 0<z ∧ 0<R) :
    Row8 a b x z p q w := by
  have eq := f.eq
  have ha := h.low
  have inc := f.incoming
  have out := f.outgoing
  have hl := f.left
  have hr := f.right
  have le : 6≤q := by
    have g : y ≤ 2*r*q := le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) f.two) f.last
    by_contra! no
    have := Nat.mul_le_mul_left (2*r) (show q ≤ 5 by omega)
    omega
  have k : 2*r*q ≤ y+den8 a b x z q := by
    unfold den8 plus8 minus8
    split_ifs with e
    · have t := Nat.mul_le_mul_left (2*(r-a)) e
      rw [Nat.mul_sub,Nat.sub_mul] at t
      omega
    · have t := Nat.mul_le_mul_left (2*(b-r)) (show 12 ≤ q by omega)
      rw [Nat.mul_sub,Nat.sub_mul _ _ q] at t
      have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 u)
      omega
  have e₁ := f.one
  rw [mul_right_comm (2*r)] at e₁
  have e₂ := f.two
  have a₁ : q*x ≤ den8 a b x z q*p := by
    have := Nat.mul_le_mul_right p k
    rw [add_mul] at this
    rw [Nat.mul_comm q]
    omega
  have a₂ : q*z ≤ den8 a b x z q*w := by
    have := Nat.mul_le_mul_right w k
    rw [add_mul] at this
    rw [Nat.mul_comm q]
    omega
  obtain ⟨l₁,l₂,l₃,l₄⟩ := live
  have nz : 0 < den8 a b x z q := by
    by_contra! no
    rw [show den8 a b x z q=0 by omega,zero_mul] at a₁
    exact (Nat.not_lt.mpr a₁) (Nat.mul_pos f.mid l₂)
  exact ⟨l₂,l₃,f.prev,f.last,le,by omega,by omega,by omega,by omega,nz,a₁,a₂⟩

/-- The additive fee can be absorbed outside the small direction box. -/
theorem small8 (ha : 46≤a) (hq : 6≤q) (hp : 0<p) (hw : 0<w) (k : ¬free8 a p q w) :
    p≤30 ∧ q≤24 ∧ w≤30 := by
  by_contra out
  have i : 46*Tile.cost p q w + 100*(24*46+fee8 q) ≤ 100*46*(p+q+w) := by
    unfold Tile.cost fee8
    dsimp only
    omega
  apply k
  unfold free8
  linarith only [Nat.mul_le_mul_left a i,Nat.mul_le_mul_right (fee8 q) ha]

theorem sum8 (f : Row8 a b x z p q w) :
    den8 a b x z q + minus8 a b q = plus8 a b q + (x+z) := by
  have := f.pos
  unfold den8 at *
  omega

theorem total8 (f : Row8 a b x z p q w) : q*(x+z) ≤ (p+w)*den8 a b x z q := by
  rw [Nat.mul_add,Nat.mul_comm (p+w),Nat.mul_add]
  exact Nat.add_le_add f.left f.right

theorem roof8 (f : Row8 a b x z p q w) : x+z ≤ roof b p q w := by
  have := f.ll
  have := f.rr
  unfold roof
  omega

private theorem floor8 {m M : ℕ} (h : Range8 a b) (l : 6≤q) (u : q≤12) (g : M≤12*b+q)
    (v : 0<M) (e : q*M ≤ m*(plus8 a b q+M-minus8 a b q)) : 25 ≤ m + q := by
  by_contra! no
  have := Nat.mul_le_mul_right (plus8 a b q+M-minus8 a b q) (show m≤24-q by omega)
  have t := e.trans this
  have := h.short
  have := h.low
  interval_cases q <;> norm_num [plus8,minus8] at t <;> omega

theorem allowed8 (h : Range8 a b) (f : Row8 a b x z p q w) : allowed a b p q w := by
  unfold allowed
  by_cases k : 12 < q
  · exact .inl k
  right
  have l := f.lo
  have hl := h.low
  have js := sum8 f
  have se := total8 f
  have gh := roof8 f
  have pos := f.xp
  have gap : plus8 a b q < minus8 a b q := by
    unfold plus8 minus8
    rw [ite_eq_left (by omega : q≤12)]
    by_cases e : q = 12
    · subst q;omega
    have := Nat.mul_le_mul_left (2*a) (show q ≤ 11 by omega)
    omega
  have ml : q ≤ p+w := by
    by_contra! no
    have := se.trans (Nat.mul_le_mul_right _ no.le)
    exact (Nat.not_lt.mpr this) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have e := Nat.mul_le_mul_right (roof b p q w-(x+z)) ml
  have t := Nat.add_le_add se e
  rw [← Nat.mul_add,← Nat.mul_add,Nat.add_sub_of_le gh,
    show den8 a b x z q + (roof b p q w-(x+z)) =
      plus8 a b q+roof b p q w-minus8 a b q by omega] at t
  exact ⟨by have := floor8 h l (by omega) (by unfold roof;omega) (by omega) t;omega,t⟩

theorem upper8 (f : Row8 a b x z p q w) : den8 a b x z q ≤ highD a b p q w := by
  have s := sum8 f
  have t := total8 f
  have := roof8 f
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

theorem bounds8 (f : Row8 a b x z p q w) :
    first8 a b p q w ≤ z ∧ z ≤ last8 a b p q w := by
  have hg := f.lo
  have up := upper8 f
  have k := sum8 f
  have pl := f.pl
  have nz := f.zp
  have rr := f.rr
  constructor
  · unfold first8
    refine max_le (by omega) ?_
    have v : minus8 a b q-(plus8 a b q+z) ≤ (p-q)*highD a b p q w/q := by
      rw [Nat.le_div_iff_mul_le (by omega),Nat.sub_mul,Nat.add_mul]
      apply le_trans _ (Nat.mul_le_mul_left _ up)
      rw [Nat.sub_mul,Nat.mul_comm p,Nat.mul_comm q]
      have eq := congrArg (·*q) k
      simp only [Nat.add_mul] at eq
      have l := f.left
      rw [Nat.mul_comm q] at l
      omega
    omega
  · unfold last8
    refine le_min (by unfold width;omega) ?_
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm z]
    exact f.right.trans (Nat.mul_le_mul_right _ up)
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost
