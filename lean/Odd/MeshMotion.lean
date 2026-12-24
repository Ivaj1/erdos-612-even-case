import Odd.MeshStep

namespace E612.Odd.Mesh
open Grid
variable {p : Params} {r c e u w f : ℕ} {T : Data p}

theorem unit_pos (hp : p.Ready) (hr : p.rank ≤ r) : 0 < unit p r := by
  have ht := hp.2.2.1
  have h₂ := hp.2.1
  have : 0 < r := by omega
  unfold unit; positivity

theorem congr (hp : p.Ready) (x : ℕ) : pos p x % 3 = 1 := by
  have he : ((p.n:ℤ)*p.h)%3=1 := by exact_mod_cast hp.2.2.2.2.2.1
  unfold pos
  rw [mul_assoc,add_comm,Int.add_mul_emod_self_left]
  exact he

theorem short (hp : p.Ready) (hr : p.rank ≤ r) (hw : w < p.cap) :
    -unit p r ≤ 3*(p.n:ℤ)*(w-(p.t:ℤ)) ∧ 3*(p.n:ℤ)*(w-(p.t:ℤ)) ≤ unit p r := by
  obtain ⟨_,_,_,_,_,_,_,lo,hi⟩ := hp
  have b : unit p p.rank ≤ unit p r := by
    unfold unit
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by omega) (by positivity)) _
  have g : 3*(p.n:ℤ)*p.t ≤ unit p p.rank := by unfold unit; exact_mod_cast lo
  have h : 3*(p.n:ℤ)*(↑(p.cap-1-p.t:ℕ):ℤ) ≤ unit p p.rank := by unfold unit; exact_mod_cast hi
  constructor
  · have := mul_nonneg (show 0 ≤ 3*(p.n:ℤ) by positivity) (show (0:ℤ) ≤ w by positivity)
    linarith only [g,b,this]
  · exact (mul_le_mul_of_nonneg_left (by omega : (w:ℤ)-p.t ≤ (↑(p.cap-1-p.t:ℕ):ℤ))
      (show 0 ≤ 3*(p.n:ℤ) by positivity)).trans (h.trans b)

theorem margin (hp : p.Ready) (hc : 1 ≤ c) (hw : w < p.cap) :
    3*(p.n:ℤ)*(w-(p.t:ℤ)) < pos p c := by
  have h := hp.2.2.2.2.2.2.1
  have hn := hp.1.1
  have := mul_lt_mul_of_pos_left (show 3*((w:ℤ)-p.t) < 3*(c:ℤ)+p.h by omega)
    (show 0 < (p.n:ℤ) by omega)
  unfold pos
  linarith only [this]

set_option maxHeartbeats 3000000 in
theorem step (h : Sound T) (hp : p.Ready) (hr : p.rank ≤ r)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hf : 1 ≤ f) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (hw' : e ≤ 2*r*w) (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = p.t*(3*r-1)+w) :
    debt T r c e u + 3*(p.n:ℤ)*p.den*p.t ≤ debt T r e f w + 3*(p.n:ℤ)*p.den*w := by
  let m := unit p r
  let x := pos p c
  let y := pos p e
  let z := m*p.n-x-y
  let F := pos p f
  let K := 3*(p.n:ℤ)
  have hn := hp.1.1
  have hk : 0 < K := by unfold K; positivity
  have hm : 0 < m := unit_pos hp hr
  have heq : x+y+z=m*p.n := by unfold z; omega
  have dx : 0 < x%m := congruence (congr hp c) hm
  have dy : 0 < y%m := congruence (congr hp e) hm
  have dz : 0 < z%m := by
    apply congruence _ hm
    have e₁ := congr hp c
    have e₂ := congr hp e
    have e₃ : m*p.n = 3*((3*(p.t:ℤ)*r+p.h)*p.n) := by unfold m unit; ring
    change x%3=1 at e₁
    change y%3=1 at e₂
    omega
  have delta : F-z = K*((w:ℤ)-p.t) := by
    have h₀ := hp.2.1
    have e₁ : (c:ℤ)+e+f = p.t*(3*(r:ℤ)-1)+w := by
      rw [← show (↑(3*r-1:ℕ):ℤ)=3*(r:ℤ)-1 by omega]
      exact_mod_cast eq
    unfold F z x y m unit pos K
    linarith only [congrArg (fun a => (p.n:ℤ)*a) e₁]
  have rot := rotate hm (Data.GridOK.cyclic h.grid hp.1) heq dx dy dz
  let A := T.G (x/m) (idx m x y) (min (p.cap:ℤ) u)
  let B := T.G (y/m) (idx m y F) (min (p.cap:ℤ) w)
  change height T.P m x y + K*A + K*p.den*p.t ≤ height T.P m y F + K*B + K*p.den*w
  rw [rot]
  by_cases big : p.cap ≤ w
  · have ht := hp.2.2.2.2.1
    have hw₀ : 0 ≤ (w:ℤ)-p.t := by omega
    have pay := sum_lower T.P hm y z F p.den p.low 1 (by
        have := mul_nonneg hk.le hw₀; omega)
      (fun l _ _ => by simpa using Data.GridOK.gradient h.grid hp.1 (y/m) l)
    have hA : A ≤ p.budget := (T.G_bounds _ _ _).2
    have hB : 0 ≤ B := (T.G_bounds _ _ _).1
    have budget : (p.budget:ℤ) ≤ ((w:ℤ)-p.t)*p.low := by
      unfold Params.budget; rw [Int.natCast_mul]
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [delta] at pay
    linarith only [pay,mul_le_mul_of_nonneg_left (hA.trans budget) hk.le,mul_nonneg hk.le hB]
  have lx : 0 < x := by unfold x pos; positivity
  have ly : 0 < y := by unfold y pos; positivity
  have lz : 0 < z := by
    have e₁ : K*((w:ℤ)-p.t) < F := margin hp hf (by omega)
    omega
  have lf : 0 < F := by unfold F pos; positivity
  have lb : y+F < m*p.n := by
    have e₁ : K*((w:ℤ)-p.t) < x := margin hp hc (by omega)
    omega
  obtain ⟨hj,hj',hl,hl'⟩ := region (p:=p) hm ly.le lz.le (by omega : y+z < m*p.n)
  obtain ⟨_,_,ho,ho'⟩ := region (p:=p) hm ly.le lf.le lb
  obtain ⟨co,ci,ex⟩ := coordinates (p:=p) hm heq dx dy dz
  have feas := feasible_of hr hm hw' weight co ex
  have hA : A = T.G (ix p (y/m) (idx m y z)) (2*(y/m)+idx m y z%2) (min (p.cap:ℤ) u) := by
    unfold A; rw [co,ci]
  have hB : B = T.G (y/m) (idx m y F) w := by
    unfold B; rw [show min (p.cap:ℤ) w = w by omega]
  have near : -m ≤ F-z ∧ F-z ≤ m := by rw [delta]; exact short hp hr (by omega)
  have tr := fun b : ℤ => h.transfer (b:=b) hp.1 hj hj' hl hl' (by omega : (1:ℤ) ≤ min (p.cap:ℤ) u)
    (by omega) (by omega : (1:ℤ) ≤ w) (by omega) feas ho ho'
  simp only [← hA,← hB] at tr
  rcases lt_trichotomy w p.t with e'|e'|e'
  · have small := idx_near hm y (show z ≤ F+m by omega)
    have d : z-F=K*((p.t:ℤ)-w) := by linarith only [delta]
    have gt := mul_pos hk (show 0 < (p.t:ℤ)-w by omega)
    have pay := sum_lower T.P hm y F z p.den (A-B) ((w:ℤ)-p.t) (by omega)
      (fun l h₁ h₂ => tr (b:=l) (by omega))
    apply le_of_mul_le_mul_left _ (by omega : 0 < (p.t:ℤ)-w)
    rw [d] at pay
    linarith only [pay]
  · have e : z=F := by rw [e',sub_self,mul_zero] at delta; omega
    have := tr (b:=idx m y F) (by rw [e]; omega)
    rw [e,e']; rw [e'] at this
    simp only [sub_self,zero_mul,sub_nonpos] at this
    exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left this hk.le) _) _
  · have small := idx_near hm y (show F ≤ z+m by omega)
    have gt := mul_pos hk (show 0 < (w:ℤ)-p.t by omega)
    have pay := sum_lower T.P hm y z F p.den (A-B) ((w:ℤ)-p.t) (by omega)
      (fun l h₁ h₂ => tr (b:=l) (by omega))
    apply le_of_mul_le_mul_left _ (by omega : 0 < (w:ℤ)-p.t)
    rw [delta] at pay
    linarith only [pay]

end E612.Odd.Mesh
