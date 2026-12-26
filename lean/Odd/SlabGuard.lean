import Odd.SlabGeometry

/-! Recover the two feasibility inequalities and the exact comparison
of source and destination from a single selected lane. -/
namespace E612.Odd.Cross.Strip.Slab.Board
open E612.Words
set_option maxHeartbeats 4000000
variable {T : Board} {n i j k v p q w a b x y m r s : ℕ}

theorem guard (hi : i<n) (hx : dig (T.X n) i=x) (hy : dig (T.Y n) i=y)
    (hv : v≤18000) (hp : p≤109) (hq : q≤36) (hm : m≤800000)
    {c : ℕ} {f : ℕ → ℕ} (l : Has n c f) (u : ∀ j<n, f j≤4095)
    (ok : f i*q+m ≤ (x+y+v)*p) :
    flag (ge n ((T.X n + T.Y n + onesAt n v)*p) (c*q+onesAt n m)) i := by
  rw [flag_ge ((((T.hX _).add (T.hY _)).add (flag_const _ _)).mul p)
    ((l.mul q).add (flag_const _ _))
    (by
      intro t ht
      have bound : dig (T.X n) t+dig (T.Y n) t+v ≤ 26190 := by
        have := T.bX ht;have := T.bY ht;omega
      exact lt_of_le_of_lt (Nat.mul_le_mul bound hp) (by decide))
    (by intro t ht;have := Nat.mul_le_mul (u t ht) hq;unfold H;omega) hi,hx,hy]
  exact ok

theorem compareAt (hi : i<n) (ha : a≤205) (hp : p≤109) (hq : q≤36) (hw : w≤109)
    (e : ¬ flag (ge n (T.V n k + onesAt n (a*27+fee q))
      (T.V n j + onesAt n (a*(p+q+w)+1))) i) :
    dig (T.V n k) i+(a*27+fee q) ≤ dig (T.V n j) i+a*(p+q+w) := by
  rw [flag_ge ((T.hV _ _).add (flag_const _ _)) ((T.hV _ _).add (flag_const _ _))
    (by intro t ht;have := T.bV k ht;unfold H fee;omega)
    (by
      intro t ht
      have := Nat.mul_le_mul ha (show p+q+w ≤ 254 by omega)
      have := T.bV j ht
      unfold H;omega) hi] at e
  omega

theorem refund (ha : 0<a) (hx : x<width b) (hy : y<width b) (hr : r<width b)
    (hs : s<width b)
    (m : T.val b r s+(a*27+fee q) ≤ T.val b x y+a*(p+q+w)) :
    Paid (T.rate a b) a x y r s p q w := by
  unfold Paid rate
  rw [ite_eq_left ⟨hr,hs⟩,ite_eq_left ⟨hx,hy⟩,←sub_div,mul_div_cancel₀ _ (by positivity : (a:ℚ)≠0)]
  have j : (T.val b r s:ℚ)+((a:ℚ)*27+↑(q-9:ℕ)) ≤ T.val b x y+(a:ℚ)*((p:ℚ)+q+w) :=
    by unfold fee at m;exact_mod_cast m
  linarith
end E612.Odd.Cross.Strip.Slab.Board
