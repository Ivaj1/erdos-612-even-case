import Odd.WeavePack
/-! Both end prices are tested in each direction. The discount is bounded
by the gain at each of the three positions, including the middle. -/
namespace E612.Odd.Weave.Rated
open E612.Words Adaptive

open Prism (col columns bound_at)
set_option maxHeartbeats 4000000

variable {a : Rates} {i j p q n x y z r : ℕ} {d : Data} {u : Bool}
def floorRoom (d : Data) (x y z w : ℕ) :=
  min (room d x w) (min (room d y w) (room d z w))
def Bonus (a : Rates) (d : Data) (x y z w : ℕ) :=
  gain a w (floorRoom d x y z w)

theorem zero_room (d : Data) (hx : key x = 0) (w : ℕ) : room d x w = 0 := by
  simp [room,extra,hx,dig_eq]

theorem delta_ok (a : Rates) (d : Data) (x y z : ℕ) :
    Has 35 (delta a d x y z) (fun m => Bonus a d x y z (m+1)) := by
  unfold delta
  split
  next e => simp [Bonus,gain,floorRoom,zero_room d e,Has,pack_const]
  split
  next e => simp [Bonus,gain,floorRoom,zero_room d e,Has,pack_const]
  split
  next e => simp [Bonus,gain,floorRoom,zero_room d e,Has,pack_const]
  exact columns _

theorem bonus_le (a : Rates) (sz : Sound a) (d : Data) (x y z : ℕ) (hn : n < 35) :
    Bonus a d x y z (n+1) ≤ 1392300 := by
  unfold Bonus gain
  refine Nat.mul_le_mul (show radius a / a.s.distance (n+1)-1 ≤ 340 from ?_)
    (show floorRoom d x y z (n+1) ≤ 4095 from ?_)
  · have := Nat.div_le_self (radius a) (a.s.distance (n+1))
    have h : radius a ≤ 340 := sz.2.1
    omega
  · have h : room d x (n+1) ≤ 4095 := by simpa only [room,Nat.add_sub_cancel] using tiny d x hn
    exact le_trans (min_le_left _ _) h

def FeeOK (a : Rates) := ∀ w : Fin 35, fee a (w.val+1) ≤ 40000
instance (a : Rates) : Decidable (FeeOK a) := by unfold FeeOK; infer_instance

theorem atEnd (sz : Sound a) (ok : FeeOK a) (hj : j ≤ 2848)
    (hq : 1 ≤ q) (hq' : q < 36) (act : j ≤ Joint.single a.s q)
    (sign : if u then a.s.t < q else q < a.s.t)
    (hr : r ≤ 131071)
    (chk : mask a.s j u &&& ge 35 (src x + credits a + neg a.s*r)
        (lab z + tolls a + delta a d i y p + ones 35 + pos a.s*r) = 0) :
    (offer x q:ℤ)+a.credit q-fees z q ≤
      ((q:ℤ)-a.s.t)*r + fee a q + Bonus a d i y p q := by
  have hn : q-1 < 35 := by omega
  have on : flag (mask a.s j u) (q-1) := by
    refine flag_and.mpr ⟨active_on hn (by rwa [Nat.sub_add_cancel hq]) hj,?_⟩
    exact Prism.trigger (fun w => if u then a.s.t < w else w < a.s.t) hn
      (by rwa [Nat.sub_add_cancel hq])
  have hv := bound_at (((Adaptive.small (x >>> 840)).add (columns a.credit)).add
      ((columns fun w => a.s.t-w).mul r))
    (((((Adaptive.small z).add (columns (fee a))).add (delta_ok a d i y p)).add (Has.const 35 1)).add
      ((columns fun w => w-a.s.t).mul r))
    (by
      intro m hm
      have h₁ := bound (x >>> 840) (by omega : m < 36)
      have h₃ : a.credit (m+1) ≤ 1000000 := sz.2.2 ⟨m,by omega⟩
      have h₄ := Nat.mul_le_mul (by have := sz.1.2.1; omega : a.s.t-(m+1) ≤ 9) hr
      unfold H; omega)
    (by
      intro m hm
      have h₁ := bound z (by omega : m < 36)
      have h₂ := Nat.mul_le_mul (by omega : m+1-a.s.t ≤ 35) hr
      have h₃ := bonus_le a sz d i y p hm
      have h₄ : fee a (m+1) ≤ 40000 := ok ⟨m,hm⟩
      unfold H; omega)
    hn on chk
  rw [Nat.sub_add_cancel hq] at hv
  rw [cost_eq]
  unfold offer src fees
  omega

def Applies (a : Rates) (d : Data) (j x y z : ℕ) :=
  ∀ q : ℕ, 1 ≤ q → q < 36 → j ≤ Joint.single a.s q →
    let cost := fun k => ((q:ℤ)-a.s.t)*rise k
    let lim := min (cost x) (cost z) + fee a q + Bonus a d x y z q
    (a.s.t < q → (offer x q:ℤ)+a.credit q-fees z q ≤ lim) ∧
    (q < a.s.t → (offer z q:ℤ)+a.credit q-fees x q ≤ lim)

theorem bridge_ok (sz : Sound a) (ok : FeeOK a) (hj : j ≤ 2848)
    (chk : bridge a d j x y z = true) : Applies a d j x y z := by
  simp only [bridge,compareAt,Bool.and_eq_true,Nat.beq_eq] at chk
  intro q hq hq' act
  dsimp only
  constructor
  · intro sign
    have h := atEnd sz ok hj hq hq' act (u:=true) sign (rise_bound x) chk.1.1
    have k := atEnd sz ok hj hq hq' act (u:=true) sign (rise_bound z) chk.1.2
    omega
  · intro sign
    have h := atEnd sz ok hj hq hq' act (u:=false) sign (rise_bound z) chk.2.1
    have k := atEnd sz ok hj hq hq' act (u:=false) sign (rise_bound x) chk.2.2
    omega
end E612.Odd.Weave.Rated
