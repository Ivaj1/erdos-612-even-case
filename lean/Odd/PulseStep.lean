import Odd.PulseShift

namespace E612.Odd.Pulse
open Grid Mesh
open Mesh.Still (mark mark_nonneg same_cell)
variable {ρ : Spec} {r c e f u w : ℕ} {a b g : ℤ} {T : Sheet ρ}

def reserve (ρ : Spec) (w : ℕ) (m y z F : ℤ) : ℤ :=
  if w < 36 then
    (ρ.credit w:ℤ)-((ρ.loss w:ℤ)+ρ.credit w)*(mark m z F + mark m (y+z) (y+F))
  else 0

def shifted (T : Sheet ρ) (r c e u : ℕ) (a b : ℤ) :=
  let m := unit ρ.params r
  let x := trans ρ c a
  let y := trans ρ e b
  height T.P m x y + 8544*T.G (x/m) (idx m x y) (min 36 u)

theorem at_boundary (T : Sheet ρ) (w : ℕ) (j l : ℤ) :
    (ρ.budget:ℤ)-ρ.loss w ≤ ((w:ℤ)-ρ.t)*(65536+slope T.P j l) := by
  have gd := T.slope j l
  rcases le_total w ρ.t with h|h
  · unfold Spec.loss
    rw [Nat.sub_eq_zero_of_le h, zero_mul, Nat.sub_zero,Int.natCast_add,Int.natCast_mul,
      Int.natCast_sub h]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left gd.2 (show 0 ≤ (ρ.t:ℤ)-w by omega)]
  · have h₁ : (ρ.budget:ℤ) - ρ.loss w ≤ ((w:ℤ)-ρ.t)*33423 := by
      unfold Spec.loss
      rw [Nat.sub_eq_zero_of_le h, zero_mul]
      omega
    exact h₁.trans (mul_le_mul_of_nonneg_left gd.1 (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem move (T : Sheet ρ) (hp : Safe ρ) (hr : ρ.start ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.t*(3*r-1)+w)
    (ha : -(ρ.radius:ℤ) ≤ a ∧ a ≤ ρ.radius)
    (hb : -(ρ.radius:ℤ) ≤ b ∧ b ≤ ρ.radius)
    (hg : -(ρ.radius:ℤ) ≤ g ∧ g ≤ ρ.radius)
    (abc : a+b+g=0) :
    let y := trans ρ e b
    let F := trans ρ f g
    let z := F-(8544:ℤ)*(w-(ρ.t:ℤ))
    shifted T r c e u a b + (8544:ℤ)*65536*ρ.t +
      (8544:ℤ)*reserve ρ w (unit ρ.params r) y z F ≤
      shifted T r e f w b g + (8544:ℤ)*65536*w := by
  let m := unit ρ.params r
  let x := trans ρ c a
  let y := trans ρ e b
  let F := trans ρ f g
  let K := (8544:ℤ)
  let z := F-K*(w-(ρ.t:ℤ))
  let v := reserve ρ w m y z F
  have hk : 0 < K := by unfold K; positivity
  have hm : 0 < m := unit_pos hp.1 hr
  have heq : x+y+z=m*(ρ.params.n:ℤ) := by
    have h₀ : 2 ≤ ρ.start := hp.1.2.1
    have e₁ : (c:ℤ)+e+f = ρ.t*(3*(r:ℤ)-1)+w := by
      rw [← show (↑(3*r-1:ℕ):ℤ)=3*(r:ℤ)-1 by omega]
      exact_mod_cast eq
    unfold z F x y trans K m Mesh.unit
    simp only [Spec.params, Nat.cast_ofNat]
    linarith only [congrArg (fun q => q*(2848:ℤ)) e₁,abc]
  have dx : 0 < x%m := congruence (phase ρ a c) hm
  have dy : 0 < y%m := congruence (phase ρ b e) hm
  have dz : 0 < z%m := by
    apply congruence _ hm
    have e₁ : x%3=1 := phase ρ a c
    have e₂ : y%3=1 := phase ρ b e
    have e₃ : m*(ρ.params.n:ℤ) = 3*((3*(ρ.t:ℤ)*r+ρ.shift)*2848) := by
      unfold m Mesh.unit Spec.params; push_cast; ring
    omega
  have delta : F-z = K*((w:ℤ)-ρ.t) := by unfold z; omega
  have rot := rotate hm T.cyclic heq dx dy dz
  let A := T.G (x/m) (idx m x y) (min (36:ℤ) u)
  let B := T.G (y/m) (idx m y F) (min (36:ℤ) w)
  change height T.P m x y + K*A + K*65536*ρ.t + K*v ≤ height T.P m y F + K*B + K*65536*w
  rw [rot]
  have hA₀ : A ≤ ρ.budget := (T.G_bounds _ _ _).2
  have hB₀ : 0 ≤ B := (T.G_bounds _ _ _).1
  by_cases big : 36 ≤ w
  · have hv : v = 0 := by unfold v reserve; split <;> omega
    rw [hv,mul_zero,add_zero]
    have ht := hp.2.1.2.1
    have hw₀ : 0 ≤ (w:ℤ)-ρ.t := by omega
    have pay := sum_lower T.P hm y z F 65536 33423 1 (by
        have := mul_nonneg hk.le hw₀; omega)
      (fun l _ _ => by simpa using (T.slope (y/m) l).1)
    have budget : (ρ.budget:ℤ) ≤ ((w:ℤ)-ρ.t)*33423 := by
      unfold Spec.budget; rw [Int.natCast_mul]
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [delta] at pay
    linarith only [pay,mul_le_mul_of_nonneg_left (hA₀.trans budget) hk.le,mul_nonneg hk.le hB₀]
  have dx' := displaced hp hr ha c
  have dy' := displaced hp hr hb e
  have df' := displaced hp hr hg f
  have lx : 0 < x := by unfold x; omega
  have ly : 0 < y := by unfold y; omega
  have lz : 0 < z := by unfold z F K; omega
  obtain ⟨hj,hj',hl,hl'⟩ := region (p:=ρ.params) hm ly.le lz.le (by linarith only [heq,lx] : y+z < m*(ρ.params.n:ℤ))
  obtain ⟨co,ci,ex⟩ := coordinates (p:=ρ.params) hm heq dx dy dz
  have feas := feasible hp hr hw' weight ⟨lx.le,dx'.2⟩ ⟨ly.le,dy'.2⟩ co ex
  have hA : A = T.G (ix ρ.params (y/m) (idx m y z)) (2*(y/m)+idx m y z%2) (min (36:ℤ) u) := by
    unfold A; rw [co,ci]
  have hB : B = T.G (y/m) (idx m y F) w := by
    unfold B; rw [show min (36:ℤ) w = w by omega]
  have tr := T.transfer hj (by simpa [Spec.params] using hj') hl (by simpa [Spec.params] using hl')
    (by omega : (1:ℤ) ≤ min (36:ℤ) u) (by omega) hw (by omega) feas
  rw [← hA] at tr
  have pay : ∀ l : ℤ, (idx m y z ≤ l ∧ l ≤ idx m y F) ∨ (idx m y F ≤ l ∧ l ≤ idx m y z) →
      A-B+v ≤ ((w:ℤ)-ρ.t)*(65536+slope T.P (y/m) l) := by
    intro l between
    by_cases same : idx m y z = idx m y F
    · have eqL : l = idx m y z := by omega
      rw [eqL,hB,← same]
      have hv : v ≤ ρ.credit w := by
        have nn := mul_nonneg (show 0 ≤ (ρ.loss w:ℤ) + ρ.credit w by omega)
          (add_nonneg (mark_nonneg m z F) (mark_nonneg m (y+z) (y+F)))
        unfold v reserve
        rw [ite_eq_left (show w < 36 by omega)]
        omega
      exact (add_le_add_right hv _).trans tr
    have cut : 1 ≤ mark m z F + mark m (y+z) (y+F) := by
      have := mark_nonneg m z F
      have := mark_nonneg m (y+z) (y+F)
      by_contra! h
      exact same (same_cell hm (by omega) (by omega))
    have hh := mul_le_mul_of_nonneg_left cut (show 0 ≤ (ρ.loss w:ℤ)+ρ.credit w by omega)
    have he : v ≤ -(ρ.loss w:ℤ) := by
      unfold v reserve
      rw [ite_eq_left (show w < 36 by omega)]
      omega
    apply le_trans _ (at_boundary T w _ _)
    omega
  rcases lt_trichotomy w ρ.t with e'|e'|e'
  · have d : z-F=K*((ρ.t:ℤ)-w) := by linarith only [delta]
    have gt := mul_pos hk (show 0 < (ρ.t:ℤ)-w by omega)
    have hh := sum_lower T.P hm y F z 65536 (A-B+v) ((w:ℤ)-ρ.t) (by omega)
      (fun l h₁ h₂ => pay l (.inr ⟨h₁,h₂⟩))
    apply le_of_mul_le_mul_left _ (by omega : 0 < (ρ.t:ℤ)-w)
    rw [d] at hh
    linarith only [hh]
  · have e : z=F := by rw [e',sub_self,mul_zero] at delta; omega
    have hh := pay (idx m y F) (by rw [e]; omega)
    rw [e,e']; rw [e',sub_self,zero_mul] at hh
    linarith only [mul_nonpos_of_nonneg_of_nonpos hk.le hh]
  · have gt := mul_pos hk (show 0 < (w:ℤ)-ρ.t by omega)
    have hh := sum_lower T.P hm y z F 65536 (A-B+v) ((w:ℤ)-ρ.t) (by omega)
      (fun l h₁ h₂ => pay l (.inl ⟨h₁,h₂⟩))
    apply le_of_mul_le_mul_left _ (by omega : 0 < (w:ℤ)-ρ.t)
    rw [delta] at hh
    linarith only [hh]

end E612.Odd.Pulse
