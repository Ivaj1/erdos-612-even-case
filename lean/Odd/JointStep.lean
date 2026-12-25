import Odd.JointShift

namespace E612.Odd.Joint
open Grid Mesh
open Mesh.Still (mark mark_nonneg same_cell)
variable {ρ : Spec} {r c e f u w : ℕ} {a b g : ℤ} {T : Sheet ρ}

def reserve (ρ : Spec) (w : ℕ) (m y z F : ℤ) : ℤ :=
  if w < 36 then
    (ρ.credit w:ℤ)-((ρ.shock w:ℤ)+ρ.credit w)*(mark m z F + mark m (y+z) (y+F))
  else 0

def shifted (T : Sheet ρ) (r c e u : ℕ) (a b : ℤ) :=
  let m := unit ρ.params r
  let x := trans ρ c a
  let y := trans ρ e b
  height T.P m x y + 8544*T.G (x/m) (idx m x y) (min 36 u)

/-- A strictly intermediate triangle forces both families of marks.
The two floors coincide separately with the two types of grid lines. -/
theorem twice {m y z F l : ℤ} (hm : 0 < m)
    (between : (idx m y z ≤ l ∧ l ≤ idx m y F) ∨ (idx m y F ≤ l ∧ l ≤ idx m y z))
    (a : l ≠ idx m y z) (b : l ≠ idx m y F) :
    2 ≤ mark m z F + mark m (y+z) (y+F) := by
  unfold mark
  rw [Mesh.Still.floor_pair hm,Mesh.Still.floor_pair hm]
  unfold idx at *
  split_ifs <;> omega

/-- For w < t the check at the source bounds the incoming correction
from above. The check with incoming cap 36 at the target bounds the
outgoing one from below. A third rise only occurs with two marks. -/
theorem backward {u v a b s f l n : ℤ}
    (t : ℕ) (_ht : 8 ≤ t) (ht' : t ≤ 9) (B : ℤ) (hb : 902421 ≤ B)
    (hu : 1 ≤ u) (hu' : u ≤ t) (hn : 1 ≤ n)
    (hw : v ≤ -(B-33423)*n)
    (h₁ : a+u*s ≤ B) (h₂ : u*f ≤ b)
    (hs : 33423 ≤ s) (hf : 33423 ≤ f) (hl : l ≤ 131071)
    (mid : l = s ∨ l = f ∨ 2 ≤ n) :
    a-b+v ≤ -(u*l) := by
  have hn₁ := mul_le_mul_of_nonneg_left hn (show 0 ≤ B-33423 by omega)
  have low₁ := mul_le_mul_of_nonneg_left hs (by omega : 0 ≤ u)
  have low₂ := mul_le_mul_of_nonneg_left hf (by omega : 0 ≤ u)
  rcases mid with e|e|h
  · rw [e]; linarith
  · rw [e]; linarith
  · have hn₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ B-33423 by omega)
    have hi := mul_le_mul_of_nonneg_left hl (by omega : 0 ≤ u)
    have he : u ≤ 9 := by omega
    linarith only [h₁,h₂,low₁,low₂,hw,hn₂,hi,he,hb]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6800000 in
theorem move (T : Sheet ρ) (hp : Safe ρ) (hr : ρ.rank ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.t*(3*r-1)+w)
    (ha : -(ρ.reach:ℤ) ≤ a ∧ a ≤ ρ.reach)
    (hb : -(ρ.reach:ℤ) ≤ b ∧ b ≤ ρ.reach)
    (hg : -(ρ.reach:ℤ) ≤ g ∧ g ≤ ρ.reach)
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
    have h₀ : 2 ≤ ρ.rank := hp.1.2.1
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
    have e₃ : m*(ρ.params.n:ℤ) = 3*((3*(ρ.t:ℤ)*r+ρ.offset)*2848) := by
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
  have tmax := hp.2.1.2.1
  have dx' := displaced hp ha c
  have dy' := displaced hp hb e
  have df' := displaced hp hg f
  have lx : 0 < x := by unfold x; omega
  have ly : 0 < y := by unfold y; omega
  have lz : 0 < z := by unfold z F K; omega
  obtain ⟨hj,hj',hl,hl'⟩ := region (p:=ρ.params) hm ly.le lz.le (by linarith only [heq,lx] : y+z < m*(ρ.params.n:ℤ))
  obtain ⟨co,ci,ex⟩ := coordinates (p:=ρ.params) hm heq dx dy dz
  have feas := feasible hp hr hu hw (by omega) hw' weight ha.2 hb.2 hg.1 abc (x:=x) (y:=y) rfl rfl co ex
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
        have nn := mul_nonneg (show 0 ≤ (ρ.shock w:ℤ) + ρ.credit w by omega)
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
    have hh := mul_le_mul_of_nonneg_left cut (show 0 ≤ (ρ.shock w:ℤ)+ρ.credit w by omega)
    have he : v ≤ -(ρ.shock w:ℤ) := by
      unfold v reserve
      rw [ite_eq_left (show w < 36 by omega)]
      omega
    by_cases up : ρ.t < w
    · have bound : (ρ.budget:ℤ) - ρ.shock w ≤ ((w:ℤ)-ρ.t)*33423 := by
        unfold Spec.shock
        rw [max_eq_right (by omega : 1 ≤ w-ρ.t),ite_eq_right (by omega)]
        omega
      have pay := bound.trans (mul_le_mul_of_nonneg_left (T.slope (y/m) l).1 (by omega))
      omega
    have ht := hp.2.1.1
    have ht' := hp.2.1.2.1
    have lt : w < ρ.t := by
      by_contra! h
      have h₁ : w = ρ.t := by omega
      rw [h₁,sub_self,mul_zero] at delta
      exact same (by rw [show z=F by omega])
    have lf : 0 ≤ F := by unfold F; omega
    have ltF : y+F < m*ρ.params.n := by
      have e : F ≤ z := by unfold K at delta; omega
      linarith only [e,heq,lx]
    obtain ⟨_,_,hlF,hF⟩ := region (p:=ρ.params) hm ly.le lf ltF
    have endCheck := T.transfer hj (by simpa [Spec.params] using hj') hlF
      (by simpa [Spec.params] using hF) (by decide : (1:ℤ) ≤ 36) le_rfl hw (by omega)
      ⟨feas.1,Or.inl rfl⟩
    rw [← hB] at endCheck
    have fromB := (T.G_bounds (ix ρ.params (y/m) (idx m y F)) (2*(y/m)+idx m y F%2) 36).1
    have toA := (T.G_bounds (y/m) (idx m y z) w).2
    have budget : 902421 ≤ (ρ.budget:ℤ) := by unfold Spec.budget; omega
    by_cases unitStep : w+1=ρ.t
    · have e₀ : (w:ℤ)-ρ.t = -1 := by omega
      rw [e₀,neg_one_mul] at tr endCheck ⊢
      have cost : (ρ.budget:ℤ)-33423-2*ρ.credit w ≤ (ρ.shock w:ℤ) := by
        unfold Spec.shock
        rw [Nat.sub_eq_zero_of_le lt.le,ite_eq_left unitStep]
        omega
      by_cases left : l=idx m y z
      · rw [left]
        linarith only [cost,he,tr,toA,endCheck,fromB,(T.slope (y/m) (idx m y F)).1]
      by_cases right : l=idx m y F
      · rw [right]
        linarith only [cost,he,tr,toA,endCheck,fromB,(T.slope (y/m) (idx m y z)).1]
      have twice' := twice hm between left right
      have twiceCost := mul_le_mul_of_nonneg_left twice' (show 0 ≤ (ρ.shock w:ℤ)+ρ.credit w by omega)
      unfold v reserve
      rw [ite_eq_left (show w<36 by omega)]
      linarith only [twiceCost,cost,he,tr,toA,endCheck,fromB,(T.slope (y/m) (idx m y z)).1,
        (T.slope (y/m) (idx m y F)).1,(T.slope (y/m) l).2,budget,
        Int.natCast_nonneg (ρ.shock w)]
    rw [show (w:ℤ)-ρ.t = -((ρ.t:ℤ)-w) by omega,neg_mul]
    apply backward (s:=65536+slope T.P (y/m) (idx m y z))
      (f:=65536+slope T.P (y/m) (idx m y F)) ρ.t ht ht' ρ.budget budget
      (by omega) (by omega) cut _ _ _ (T.slope _ _).1 (T.slope _ _).1 (T.slope _ _).2
    · by_cases left : l=idx m y z
      · exact .inl (by rw [left])
      by_cases right : l=idx m y F
      · exact .inr (.inl (by rw [right]))
      exact .inr (.inr (twice hm between left right))
    · have cost : (ρ.shock w:ℤ) = (ρ.budget:ℤ)-33423 := by
        unfold Spec.shock
        rw [Nat.sub_eq_zero_of_le lt.le,ite_eq_right unitStep]
        omega
      have paid := mul_le_mul_of_nonneg_left cut (Int.natCast_nonneg (ρ.credit w))
      unfold v reserve
      rw [ite_eq_left (show w<36 by omega),cost]
      linarith only [paid]
    · linarith only [tr,toA,Int.natCast_nonneg (ρ.credit w)]
    · linarith only [endCheck,fromB,Int.natCast_nonneg (ρ.credit w)]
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

end E612.Odd.Joint
