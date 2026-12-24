import Odd.StillCross
import Odd.StillShift

namespace E612.Odd.Mesh.Still
open Grid Fast
variable {p : Params} {r c e f u w i : ℕ} {a b g : ℤ} {T : Data p}

def reserve (p : Params) (w : ℕ) (m y z F : ℤ) :=
  if w ≠ p.t ∧ w < p.cap then
    1-(cost p : ℤ)*(mark m z F + mark m (y+z) (y+F))
  else 0

def shifted (T : Data p) (r c e u : ℕ) (a b : ℤ) (i : ℕ) :=
  let m := unit p r
  let x := trans p c a i
  let y := trans p e b i
  height T.P m x y + 3*(p.n:ℤ)*T.G (x/m) (idx m x y) (min p.cap u)

theorem at_boundary (ok : Checked T) (hp : Safe p) (w : ℕ) (j l : ℤ) :
    -(p.t:ℤ)*69631 ≤ ((w:ℤ)-p.t)*(p.den+slope T.P j l) := by
  have gd := Data.GridOK.gradient ok.grid hp.1.1 j l
  have lo : 0 ≤ (p.den:ℤ)+slope T.P j l := by omega
  have up : (p.den:ℤ)+slope T.P j l ≤ 69631 := by
    have := T.P_bounds (j+l%2) (l/2+1)
    have := T.P_bounds (j+l%2) (l/2)
    have := hp.2.1.2.2.2.2.2
    unfold Grid.slope
    omega
  linarith only [mul_nonneg (Int.natCast_nonneg w) lo,
    mul_le_mul_of_nonneg_left up (Int.natCast_nonneg p.t)]

set_option maxHeartbeats 4000000 in
theorem move (ok : Checked T) (hp : Safe p) (hr : p.rank ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = p.t*(3*r-1)+w)
    (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) (hg : -2 ≤ g ∧ g ≤ 2)
    (abc : a+b+g=0) (hi : i < count p) :
    let y := trans p e b i
    let F := trans p f g i
    let z := F-3*(p.n:ℤ)*(w-(p.t:ℤ))
    shifted T r c e u a b i + 3*(p.n:ℤ)*p.den*p.t +
      3*(p.n:ℤ)*reserve p w (unit p r) y z F ≤
      shifted T r e f w b g i + 3*(p.n:ℤ)*p.den*w := by
  let m := unit p r
  let x := trans p c a i
  let y := trans p e b i
  let F := trans p f g i
  let K := 3*(p.n:ℤ)
  let z := F-K*(w-(p.t:ℤ))
  let v := reserve p w m y z F
  have hn := hp.1.1.1
  have hk : 0 < K := by unfold K; positivity
  have hm : 0 < m := unit_pos hp.1 hr
  have heq : x+y+z=m*p.n := by
    have h₀ := hp.1.2.1
    have e₁ : (c:ℤ)+e+f = p.t*(3*(r:ℤ)-1)+w := by
      rw [← show (↑(3*r-1:ℕ):ℤ)=3*(r:ℤ)-1 by omega]
      exact_mod_cast eq
    unfold z F x y trans pos K m unit
    linarith only [congrArg (fun q => q*(p.n:ℤ)) e₁,congrArg (fun q => q*pitch p*i) abc]
  have dx : 0 < x%m := congruence (phase hp a c i) hm
  have dy : 0 < y%m := congruence (phase hp b e i) hm
  have dz : 0 < z%m := by
    apply congruence _ hm
    have e₁ : x%3=1 := phase hp a c i
    have e₂ : y%3=1 := phase hp b e i
    have e₃ : m*p.n = 3*((3*(p.t:ℤ)*r+p.h)*p.n) := by unfold m unit; ring
    omega
  have delta : F-z = K*((w:ℤ)-p.t) := by unfold z; omega
  have rot := rotate hm (Data.GridOK.cyclic ok.grid hp.1.1) heq dx dy dz
  let A := T.G (x/m) (idx m x y) (min (p.cap:ℤ) u)
  let B := T.G (y/m) (idx m y F) (min (p.cap:ℤ) w)
  change height T.P m x y + K*A + K*p.den*p.t + K*v ≤ height T.P m y F + K*B + K*p.den*w
  rw [rot]
  have hA₀ : A ≤ p.budget := (T.G_bounds _ _ _).2
  have hB₀ : 0 ≤ B := (T.G_bounds _ _ _).1
  by_cases big : p.cap ≤ w
  · have hv : v = 0 := by unfold v reserve; split <;> omega
    rw [hv,mul_zero,add_zero]
    have ht := hp.1.2.2.2.2.1
    have hw₀ : 0 ≤ (w:ℤ)-p.t := by omega
    have pay := sum_lower T.P hm y z F p.den p.low 1 (by
        have := mul_nonneg hk.le hw₀; omega)
      (fun l _ _ => by simpa using Data.GridOK.gradient ok.grid hp.1.1 (y/m) l)
    have budget : (p.budget:ℤ) ≤ ((w:ℤ)-p.t)*p.low := by
      unfold Params.budget; rw [Int.natCast_mul]
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [delta] at pay
    linarith only [pay,mul_le_mul_of_nonneg_left (hA₀.trans budget) hk.le,mul_nonneg hk.le hB₀]
  have dx' := displaced hp ha hi c
  have dy' := displaced hp hb hi e
  have df' := displaced hp hg hi f
  have pitch₀ := pitch_pos hp
  have dis := reach hp (w:=w) (by omega)
  have lx : 0 < x := by unfold x; omega
  have ly : 0 < y := by unfold y; omega
  have lz : 0 < z := by unfold z F K; omega
  obtain ⟨hj,hj',hl,hl'⟩ := region (p:=p) hm ly.le lz.le (by omega : y+z < m*p.n)
  obtain ⟨co,ci,ex⟩ := coordinates (p:=p) hm heq dx dy dz
  have feas := feasible_shift hp hr (by omega) hw' weight ⟨lx.le,dx'.2⟩ ⟨ly.le,dy'.2⟩ co ex
  have hA : A = T.G (ix p (y/m) (idx m y z)) (2*(y/m)+idx m y z%2) (min (p.cap:ℤ) u) := by
    unfold A; rw [co,ci]
  have hB : B = T.G (y/m) (idx m y F) w := by
    unfold B; rw [show min (p.cap:ℤ) w = w by omega]
  have tr := transfer ok hp.2.1 (by have := hp.1.2.1; omega) hp.1.1 hj hj' hl hl'
    (by omega : (1:ℤ) ≤ min (p.cap:ℤ) u) (by omega) (by omega : (1:ℤ) ≤ w) (by omega) feas
  rw [← hA] at tr
  have pay : ∀ l : ℤ, (idx m y z ≤ l ∧ l ≤ idx m y F) ∨ (idx m y F ≤ l ∧ l ≤ idx m y z) →
      A-B+v ≤ ((w:ℤ)-p.t)*(p.den+slope T.P (y/m) l) := by
    intro l between
    by_cases same : idx m y z = idx m y F
    · have eqL : l = idx m y z := by omega
      rw [eqL,hB,← same]
      have hv : v ≤ (if (w:ℤ) = p.t then 0 else 1) := by
        have nn := mul_nonneg (Int.natCast_nonneg (cost p))
          (add_nonneg (mark_nonneg m z F) (mark_nonneg m (y+z) (y+F)))
        unfold v reserve
        split_ifs <;> omega
      exact (add_le_add_right hv _).trans tr
    have ne : w ≠ p.t := by
      intro hit
      rw [hit,sub_self,mul_zero] at delta
      exact same (by rw [show z=F by omega])
    have cut : 1 ≤ mark m z F + mark m (y+z) (y+F) := by
      have := mark_nonneg m z F
      have := mark_nonneg m (y+z) (y+F)
      by_contra! h
      exact same (same_cell hm (by omega) (by omega))
    have hh := mul_le_mul_of_nonneg_left cut (Int.natCast_nonneg (cost p))
    have he : v ≤ 1 - cost p := by
      unfold v reserve
      rw [ite_eq_left (show w ≠ p.t ∧ w < p.cap by omega)]
      omega
    apply le_trans _ (at_boundary ok hp w _ _)
    unfold cost at he
    push_cast at he
    omega
  rcases lt_trichotomy w p.t with e'|e'|e'
  · have d : z-F=K*((p.t:ℤ)-w) := by linarith only [delta]
    have gt := mul_pos hk (show 0 < (p.t:ℤ)-w by omega)
    have hh := sum_lower T.P hm y F z p.den (A-B+v) ((w:ℤ)-p.t) (by omega)
      (fun l h₁ h₂ => pay l (.inr ⟨h₁,h₂⟩))
    apply le_of_mul_le_mul_left _ (by omega : 0 < (p.t:ℤ)-w)
    rw [d] at hh
    linarith only [hh]
  · have e : z=F := by rw [e',sub_self,mul_zero] at delta; omega
    have hh := pay (idx m y F) (by rw [e]; omega)
    rw [e,e']; rw [e',sub_self,zero_mul] at hh
    linarith only [mul_nonpos_of_nonneg_of_nonpos hk.le hh]
  · have gt := mul_pos hk (show 0 < (w:ℤ)-p.t by omega)
    have hh := sum_lower T.P hm y z F p.den (A-B+v) ((w:ℤ)-p.t) (by omega)
      (fun l h₁ h₂ => pay l (.inl ⟨h₁,h₂⟩))
    apply le_of_mul_le_mul_left _ (by omega : 0 < (w:ℤ)-p.t)
    rw [delta] at hh
    linarith only [hh]

end E612.Odd.Mesh.Still
