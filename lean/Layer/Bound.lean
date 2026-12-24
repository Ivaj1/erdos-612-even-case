import E612full
import Layer.Sound

/-!
For a triple b,c,e write u = b+c+e-d. Condition (S) says c ≤ s u.
If w is the next such excess, (P) implies the inequality in 'joint' below.
This eliminates both clique sizes from the stored states. A step incurs
deficit h - 2w = 3p - 2(c+e+f). The first layer of neighbours absorbs
the final deficit, leaving the same additive constant as the original proof.
-/
namespace E612.Table
open Finset
variable {b c e f s v d k u w : ℕ} {T : Table}

theorem excess (hs : 1 ≤ s) (hc : 1 ≤ c) (h : condS d b c e s) :
    let u := b+c+e-d
    1 ≤ u ∧ b+c+e = d+u ∧ c ≤ s*u := by
  unfold condS at h
  have he : s*d+c ≤ s*(b+c+e) := by
    have := congrArg (fun x : ℕ => x*c) (Nat.sub_add_cancel hs)
    nlinarith
  have hd : d < b+c+e := Nat.lt_of_mul_lt_mul_left (show s*d < s*(b+c+e) by omega)
  have := congrArg (fun x : ℕ => s*x) (Nat.add_sub_of_le hd.le)
  dsimp only
  rw [Nat.mul_add] at this
  omega

theorem joint (hs : 1 ≤ s) (hv : 1 ≤ v) (hu : b+c+e = d+u) (hw : c+e+f = d+w)
    (h : condP k d b c e f s v) :
    c+e+s*(w-u)+v*(u-w) ≤ k * max u w := by
  obtain ⟨⟨y,_,_,hy,hy'⟩,⟨z,_,_,hz,hz'⟩⟩ := h
  rcases le_total u w with hle|hle
  · rw [max_eq_right hle, Nat.sub_eq_zero_of_le hle, Nat.mul_zero, add_zero]
    have h1 := congrArg (fun x : ℕ => x*(c+e)) (Nat.sub_add_cancel (show 1 ≤ s+y by omega))
    have h2 := congrArg (fun x : ℕ => s*x) hu
    have h3 := congrArg (fun x : ℕ => y*x) hw
    have h4 := congrArg (fun x : ℕ => s*x) (Nat.sub_add_cancel hle)
    apply le_trans _ (Nat.mul_le_mul_right w hy)
    nlinarith only [h1,h2,h3,h4,hy']
  · rw [max_eq_left hle, Nat.sub_eq_zero_of_le hle, Nat.mul_zero, add_zero]
    have h1 := congrArg (fun x : ℕ => x*(c+e)) (Nat.sub_add_cancel (show 1 ≤ z+v by omega))
    have h2 := congrArg (fun x : ℕ => z*x) hu
    have h3 := congrArg (fun x : ℕ => v*x) hw
    have h4 := congrArg (fun x : ℕ => v*x) (Nat.sub_add_cancel hle)
    apply le_trans _ (Nat.mul_le_mul_right u hz)
    nlinarith only [h1,h2,h3,h4,hz']

private def phase : ℕ → ℕ
  | 0 => next 0
  | i+1 => next (phase i)

private theorem phase_lt (i : ℕ) : phase i < 3 := by
  induction i with
  | zero => decide
  | succ i ih => exact next_lt ih

private theorem triple_sum (n : ℕ → ℕ) (L : ℕ) :
    3 * (∑ i ∈ range (L+2), n i) =
    (∑ i ∈ range L, (n i + n (i+1) + n (i+2))) + 2*n 0 + n 1 + n L + 2*n (L+1) := by
  induction L with
  | zero => simp [sum_range_succ]; omega
  | succ L ih =>
    rw [show L.succ + 2 = L+2+1 by omega, sum_range_succ _ (L+2), sum_range_succ _ L]
    change _ = _ + 2*n (L+2)
    omega

theorem sequence (ok : T.Checked) {p : ℕ} (hp : 2 ≤ p) (hbal : 2*T.d+T.h = 3*p)
    (n s : ℕ → ℕ) (D : ℕ) (hfirst : T.d ≤ n 1)
    (hl : ∀ i ≤ D, 1 ≤ s i ∧ s i ≤ T.k ∧ s i ≤ n i)
    (hS : ∀ j, condS T.d (n j) (n (j+1)) (n (j+2)) (s (j+1)))
    (hP : ∀ j, condP T.k T.d (n j) (n (j+1)) (n (j+2)) (n (j+3)) (s (j+1)) (s (j+2))) :
    p * (D+1) + 4 ≤ 2 * (∑ i ∈ range (D+1), n i) + 2*p := by
  have hn : ∀ i ≤ D, 1 ≤ n i := fun i hi => (hl i hi).1.trans (hl i hi).2.2
  cases D with
  | zero => simp; have := hn 0 le_rfl; omega
  | succ L =>
    let sz := fun i => n i + n (i+1) + n (i+2)
    let u := fun i => sz i - T.d
    let a := fun i => T.debt (phase i) (n (i+1)) (n (i+2)) (u i)
    have hu : ∀ i < L, 1 ≤ u i ∧ sz i = T.d+u i ∧ n (i+1) ≤ s (i+1)*u i := by
      intro i hi
      exact excess (hl (i+1) (by omega)).1 (hn (i+1) (by omega)) (hS i)
    have pref : ∀ i < L, 3*p*(i+1) ≤ 2 * (∑ j ∈ range (i+1), sz j) + a i := by
      intro i
      induction i with
      | zero =>
        intro hi
        obtain ⟨hw,heq,hv⟩ := hu 0 hi
        have hinit : T.h ≤ a 0 + 2*u 0 :=
          initial ok (show 0 < 3 by decide) hw (hn 0 (by omega)) (hn 1 (by omega))
            (hn 2 (by omega)) heq (hv.trans (Nat.mul_le_mul_right _ (hl 1 (by omega)).2.1))
        rw [sum_range_succ, sum_range_zero, zero_add, Nat.mul_one]
        omega
      | succ i ih =>
        intro hi
        obtain ⟨hu0,heq0,hs0⟩ := hu i (by omega)
        obtain ⟨hu1,heq1,hs1⟩ := hu (i+1) hi
        have h0 := hl (i+1) (by omega)
        have h1 := hl (i+2) (by omega)
        have hpair := joint h0.1 h1.1 heq0 heq1 (hP i)
        have hce : n (i+1) + n (i+2) < T.d + u i := by
          have := hn i (by omega)
          unfold sz at heq0
          omega
        have ht : a i + T.h ≤ a (i+1) + 2*u (i+1) :=
          transition ok (phase_lt i) hu0 hu1 (hn (i+1) (by omega)) (hn (i+2) (by omega))
            (hn (i+3) (by omega)) hce heq1 hs0 h0.2.1 hs1 h1.2.1 hpair
        have := ih (by omega)
        rw [sum_range_succ _ (i+1), Nat.mul_succ _ (i+1)]
        omega
    have total : 3*p*L ≤ 2 * (∑ j ∈ range L, sz j) + T.M := by
      cases L with
      | zero => simp
      | succ i =>
        have hce : n (i+1) + n (i+2) < T.d + u i := by
          have := hn i (by omega)
          have heq := (hu i (by omega)).2.1
          unfold sz at heq
          omega
        have hfin : a i ≤ T.M := debt_bound ok (phase_lt i) hce
        exact (pref i (by omega)).trans (Nat.add_le_add le_rfl hfin)
    have ht := triple_sum n L
    have h0 := hn 0 (by omega)
    have hL := hn L (by omega)
    have hD := hn (L+1) (by omega)
    have hb := ok.bounds
    change 3*p*L ≤ 2 * (∑ i ∈ range L, (n i + n (i+1) + n (i+2))) + T.M at total
    rw [show L.succ + 1 = L+2 by omega, Nat.mul_add p L 2]
    rw [Nat.mul_assoc] at total
    omega

theorem sharp (ok : T.Checked) (r t : ℕ) (hr : 2 ≤ r) (ht : 0 < t)
    (hk : T.k = 2*r-1) (hd : T.d = t*((r-1)*(3*r+2)))
    (hp : 2*T.d+T.h = 3*(t*(2*r^2-1))) : SharpAt r (t*((r-1)*(3*r+2))) := by
  apply sharp_of_seq r t hr ht
  intro k d p n s D hp2 hfirst h1 hs hpair
  exact sequence ok hp2 hp n s D (hd ▸ hfirst) (hk ▸ h1) (hd ▸ hs) (by rw [hk,hd]; exact hpair)

end E612.Table
