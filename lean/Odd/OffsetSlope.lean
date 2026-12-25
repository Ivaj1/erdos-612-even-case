import Odd.OffsetTriangle

/-! Three legal original transitions quantify how fast the projected
labels must change at fixed scale. They have distinct endpoints and do
not form a word. -/
namespace E612.Odd.Offset
variable {r s t p q h u : ℕ} {K : ℤ} {P : Labels}

theorem slice (hr : 0 < r) (P : Labels) (s p y u b a : ℕ)
    (he : s*y=a+b*r) (ha : a < r) :
    triangle P r s (p*r) y u =
      (r:ℤ)*P (s*p) b u + a*(P (s*p) (b+1) u-P (s*p) b u) := by
  have x : s*(p*r) = s*p*r := by ring
  have e : s*(p*r+y) = a+(s*p+b)*r := by rw [Nat.mul_add,he,x];ring
  have hq : s*(p*r)/r = s*p := by rw [x,Nat.mul_div_cancel _ hr]
  have hc : cut r s (p*r) = r := by simp [cut,x]
  have hq' : s*(p*r+y)/r = s*p+b := by
    rw [e,Nat.add_mul_div_right _ _ hr,Nat.div_eq_of_lt ha,zero_add]
  have hc' : cut r s (p*r+y) = r-a := by
    rw [cut,e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
  rw [triangle,hc,hc',three,min_eq_right (Nat.sub_le _ _),max_eq_left (Nat.sub_le _ _)]
  simp only [Nat.sub_self,Nat.sub_sub_self ha.le,Nat.sub_eq_zero_of_le (Nat.sub_le r a),
    hq,hq',add_zero, Nat.add_sub_cancel_left,show s*p+b+1-s*p = b+1 by omega,
    Int.natCast_zero,zero_mul,Int.ofNat_sub ha.le]
  ring

theorem straight (hr : 0 < r) (P : Labels) (s p q u : ℕ) :
    triangle P r s (p*r) (q*r) u = (r:ℤ)*P (s*p) (s*q) u := by
  rw [slice hr P s p (q*r) u (s*q) 0 (by ring) hr]
  simp

theorem down (hr : 0 < r) (P : Labels) (p u : ℕ)
    (hs : 0 < s) (hq : 0 < q) (hh : 0 < h) (small : s*h < r) :
    triangle P r s (p*r) (q*r-h) u =
      (r:ℤ)*P (s*p) (s*q) u + (s*h:ℕ)*(P (s*p) (s*q-1) u-P (s*p) (s*q) u) := by
  have e : s*(q*r-h) = r-s*h + (s*q-1)*r := by
    have g := Nat.mul_le_mul_right r (show 1 ≤ s*q from Nat.mul_pos hs hq)
    rw [Nat.mul_sub,← Nat.mul_assoc,Nat.sub_mul]
    simp only [one_mul] at *
    omega
  have pos : 0 < s*h := Nat.mul_pos hs hh
  rw [slice hr P s p (q*r-h) u _ _ e (by omega),
    Nat.sub_add_cancel (show 1 ≤ s*q from Nat.mul_pos hs hq),Int.ofNat_sub small.le]
  ring

def force (P : Labels) (s t : ℕ) : ℤ :=
  let a := s*(3*t-2)
  (↑(s*(t-2):ℕ):ℤ)*(P s (s-1) 2-P s s 2 + (P s (a-1) 2-P s a 2)) +
    (s*t:ℕ)*(P a (s+1) (2*t)-P a s (2*t))

theorem necessary (ht : 5 ≤ t) (hs : 0 < s) (big : s*t < r) (pay : Reduced P K r s t) :
    (r:ℤ)*K*((t:ℤ)-4) ≤ force P s t := by
  let q := 3*t-2
  have tr : t < r := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hs) big
  have hr : 0 < r := by omega
  have hq : 0 < q := by unfold q;omega
  have lower : r ≤ q*r := Nat.le_mul_of_pos_left _ hq
  have eq : q*r+2*r=3*t*r := by
    rw [← Nat.add_mul,show q+2=3*t by unfold q;omega]
  have e : t*(3*r-1)+t=3*t*r := by
    calc
      _ = t*((3*r-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*r)];ring
  have pair : q*r*2+1*r*(2*t) ≤ 2*r*(2*t)*2 := by linarith only [eq,Nat.zero_le r]
  have e₁ := pay (q*r) (1*r) (1*r-(t-2)) (2*t) 2 (by positivity) (by positivity)
    (by simp;omega) (by omega) (by decide) pair (by omega)
  have e₂ := pay (1*r) (1*r) (q*r-(t-2)) 2 2 (by positivity) (by positivity)
    (by omega) (by decide) (by decide) (by omega) (by omega)
  have e₃ := pay (1*r) (q*r) (1*r+t) 2 (2*t) (by positivity) (by positivity)
    (by omega) (by decide) (by omega) (by linarith only [pair]) (by omega)
  have small : s*(t-2) < r := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) big
  rw [straight hr,down hr P 1 2 hs (by decide) (by omega) small] at e₁
  rw [straight hr,down hr P 1 2 hs hq (by omega) small] at e₂
  rw [straight hr,slice hr P s q (1*r+t) (2*t) s (s*t) (by ring) big] at e₃
  simp only [mul_one] at e₁ e₂ e₃
  change _ ≤ (↑(s*(t-2):ℕ):ℤ)*(P s (s-1) 2-P s s 2 + (P s (s*q-1) 2-P s (s*q) 2)) +
    (s*t:ℕ)*(P (s*q) (s+1) (2*t)-P (s*q) s (2*t))
  norm_num only [Int.natCast_mul,Nat.cast_ofNat] at e₁ e₂ e₃ ⊢
  linarith only [e₁,e₂,e₃]

/-- One fixed table and scale cannot cover a tail, even with a coefficient
chosen independently on every transition as in Local. -/
theorem no_fixed_tail (ht : 5 ≤ t) (hs : 0 < s) (hk : 0 < K) (P : Labels) (R : ℕ) :
    ∃ r ≥ R, 2 ≤ r ∧ ¬Reduced P K r s t := by
  let r := R+s*t+(force P s t).toNat+2
  have big : s*t < r := by unfold r;omega
  have above : force P s t < r := by unfold r;omega
  refine ⟨r,by unfold r;omega,by unfold r;omega,fun h => ?_⟩
  have a : (r:ℤ) ≤ r*K := le_mul_of_one_le_right (by positivity) (by omega)
  have b : (r:ℤ)*K ≤ r*K*((t:ℤ)-4) :=
    le_mul_of_one_le_right (by positivity) (by omega)
  exact (not_le_of_gt above) (a.trans (b.trans (necessary ht hs big h)))

end E612.Odd.Offset
