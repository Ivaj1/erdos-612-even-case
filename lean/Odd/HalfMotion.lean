import Odd.MeshWindow

/-! A step from inside the chart to outside can only start in row zero.
The original half-budget test follows from the global bound. A cheaper
local check on that single row can also justify a smaller boundary charge. -/
namespace E612.Odd.Mesh.Half
open Grid
variable {p : Params} {r c e u w f : ℕ} {T : Data p}

def Geometry (p : Params) : Prop :=
  p.Regular ∧ 2 ≤ p.rank ∧ 0 < p.t ∧ 0 < p.den ∧ p.t < p.cap ∧
  (p.n*p.h)%3=1 ∧ 0 < p.h ∧
  3*p.n*p.t ≤ 9*p.t*p.rank+3*p.h ∧
  3*p.n*(p.cap-1-p.t) ≤ 2*(9*p.t*p.rank+3*p.h)

instance (p : Params) : Decidable (Geometry p) := by
  unfold Geometry Params.Regular; infer_instance

def Short (p : Params) := 3*p.n*(p.cap-1-p.t) ≤ 9*p.t*p.rank+3*p.h
instance (p : Params) : Decidable (Short p) := by unfold Short; infer_instance

def Ready (p : Params) := Geometry p ∧ 3*((p.cap-p.t+1)/2) ≤ p.h+5 ∧ Short p
instance (p : Params) : Decidable (Ready p) := by unfold Ready; infer_instance

def depth (p : Params) := (p.h+5)/3
def border (T : Data p) :=
  ∀ l : Fin (2*p.n), ∀ u : Fin p.cap, T.g 0 l.val (u.val+1) ≤ 2*(depth p*p.low)
instance (T : Data p) : Decidable (border T) := by unfold border; infer_instance

theorem automatic (T : Data p) (h : Ready p) : border T := by
  intro l u
  have ht := h.2.1
  have le : p.cap-p.t ≤ 2*depth p := by unfold depth; omega
  rw [← Nat.mul_assoc]
  exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ le)

def charge (T : Data p) (m x y u : ℤ) :=
  if x+y < m*p.n then T.G (x/m) (idx m x y) u else min (p.budget:ℤ) (depth p*p.low)

theorem bounds (T : Data p) (m x y u : ℤ) :
    0 ≤ charge T m x y u ∧ charge T m x y u ≤ p.budget := by
  unfold charge
  split
  · exact T.G_bounds _ _ _
  · have : 0 ≤ (depth p:ℤ)*p.low := by positivity
    omega

def debt (T : Data p) (r c e u : ℕ) :=
  height T.P (unit p r) (pos p c) (pos p e) +
  3*(p.n:ℤ)*charge T (unit p r) (pos p c) (pos p e) (min p.cap u)

theorem unit_pos (hp : Geometry p) (hr : p.rank ≤ r) : 0 < unit p r := by
  have ht := hp.2.2.1
  have h₂ := hp.2.1
  have : 0 < r := by omega
  unfold unit; positivity

theorem congr (hp : Geometry p) (x : ℕ) : pos p x % 3 = 1 := by
  have he : ((p.n:ℤ)*p.h)%3=1 := by exact_mod_cast hp.2.2.2.2.2.1
  unfold pos
  rw [mul_assoc,add_comm,Int.add_mul_emod_self_left]
  exact he

def Far (T : Data p) : Prop :=
  ∀ {r w : ℕ}, p.rank ≤ r → w < p.cap → unit p r < 3*(p.n:ℤ)*(w-(p.t:ℤ)) →
  ∀ {j l b u : ℤ}, 0 ≤ j → j < p.n → 0 ≤ l → l < 2*(p.n:ℤ)-1-2*j →
    1 ≤ u → u ≤ p.cap → l ≤ b → b ≤ l+4 →
    T.G (ix p j l) (2*j+l%2) u ≤ ((w:ℤ)-p.t)*(p.den+slope T.P j b)

theorem short_enough (T : Data p) (ok : Short p) : Far T := by
  intro r w hr hw h
  have a := mul_le_mul_of_nonneg_left (show (w:ℤ)-p.t ≤ (↑(p.cap-1-p.t:ℕ):ℤ) by omega)
    (show 0 ≤ 3*(p.n:ℤ) by positivity)
  have top : 3*(p.n:ℤ)*(↑(p.cap-1-p.t:ℕ):ℤ) ≤ unit p p.rank := by
    unfold unit; exact_mod_cast (show 3*p.n*(p.cap-1-p.t) ≤ 9*p.t*p.rank+3*p.h from ok)
  have b : unit p p.rank ≤ unit p r := by
    unfold unit
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by omega) (by positivity)) _
  exact (not_lt_of_ge (a.trans (top.trans b)) h).elim

theorem short (hp : Geometry p) (hr : p.rank ≤ r) (hw : w < p.cap) :
    -unit p r ≤ 3*(p.n:ℤ)*(w-(p.t:ℤ)) ∧ 3*(p.n:ℤ)*(w-(p.t:ℤ)) ≤ 2*unit p r := by
  obtain ⟨_,_,_,_,_,_,_,lo,hi⟩ := hp
  have b : unit p p.rank ≤ unit p r := by
    unfold unit
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by omega) (by positivity)) _
  have g : 3*(p.n:ℤ)*p.t ≤ unit p p.rank := by unfold unit; exact_mod_cast lo
  have h : 3*(p.n:ℤ)*(↑(p.cap-1-p.t:ℕ):ℤ) ≤ 2*unit p p.rank := by unfold unit; exact_mod_cast hi
  constructor
  · have := mul_nonneg (show 0 ≤ 3*(p.n:ℤ) by positivity) (show (0:ℤ) ≤ w by positivity)
    linarith only [g,b,this]
  · exact (mul_le_mul_of_nonneg_left (by omega : (w:ℤ)-p.t ≤ (↑(p.cap-1-p.t:ℕ):ℤ))
      (show 0 ≤ 3*(p.n:ℤ) by positivity)).trans (by omega)

theorem margin (hp : Geometry p) (hc : 1 ≤ c)
    (hw : pos p c ≤ 3*(p.n:ℤ)*(w-(p.t:ℤ))) : p.t + depth p ≤ w := by
  unfold depth
  have hn := hp.1.1
  by_contra! hlt
  have := mul_lt_mul_of_pos_left (show 3*((w:ℤ)-p.t) < 3*(c:ℤ)+p.h by omega)
    (show 0 < (p.n:ℤ) by omega)
  unfold pos at hw
  linarith only [this,hw]

theorem on_border (bd : border T) {x y m v : ℤ}
    (hm : 0 < m) (dx : 0 < x%m) (lx : 0 < x) (ly : 0 < y)
    (left : x+y < m*p.n) (low : 1 ≤ v) (high : v ≤ p.cap) (small : x ≤ m) :
    charge T m x y v ≤ 2*((depth p:ℤ)*p.low) := by
  have e : x < m := by
    rcases small.eq_or_lt with z|z
    · rw [z,Int.emod_self] at dx
      omega
    exact z
  have row : x/m = 0 := Int.ediv_eq_zero_of_lt lx.le e
  obtain ⟨_,_,hl,hl'⟩ := region (p:=p) hm lx.le ly.le left
  rw [charge,ite_eq_left left,row,Data.G]
  have le := bd ⟨(idx m x y).toNat,by omega⟩ ⟨v.toNat-1,by omega⟩
  dsimp only at le
  rw [Nat.sub_add_cancel (by omega : 1 ≤ v.toNat)] at le
  exact_mod_cast le

set_option maxHeartbeats 4800000 in
theorem step (h : Sound T) (bd : border T) (wide : Far T) (hp : Geometry p) (hr : p.rank ≤ r)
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
  let A := charge T m x y (min (p.cap:ℤ) u)
  let B := charge T m y F (min (p.cap:ℤ) w)
  change height T.P m x y + K*A + K*p.den*p.t ≤ height T.P m y F + K*B + K*p.den*w
  rw [rot]

  have ht := hp.2.2.2.2.1
  have pay_if : p.t ≤ w → A-B ≤ ((w:ℤ)-p.t)*p.low →
      height T.P m y z + K*A + K*p.den*p.t ≤ height T.P m y F + K*B + K*p.den*w := by
    intro hw₀ paid
    have hw₀ : 0 ≤ (w:ℤ)-p.t := by omega
    have pay := sum_lower T.P hm y z F p.den p.low 1 (by
        have := mul_nonneg hk.le hw₀; omega)
      (fun l _ _ => by simpa using Data.GridOK.gradient h.grid hp.1 (y/m) l)
    rw [delta] at pay
    linarith only [pay,mul_le_mul_of_nonneg_left paid hk.le]
  by_cases big : p.cap ≤ w
  · have hA : A ≤ p.budget := (bounds _ _ _ _ _).2
    have hB : 0 ≤ B := (bounds _ _ _ _ _).1
    apply pay_if (by omega)
    have budget : (p.budget:ℤ) ≤ ((w:ℤ)-p.t)*p.low := by
      unfold Params.budget; rw [Int.natCast_mul]
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega
  have lx : 0 < x := by unfold x pos; positivity
  have ly : 0 < y := by unfold y pos; positivity
  have lf : 0 < F := by unfold F pos; positivity
  have payDepth : p.t + depth p ≤ w →
      (depth p:ℤ)*p.low ≤ ((w:ℤ)-p.t)*p.low := fun high =>
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  by_cases left : x+y < m*p.n
  case neg =>
    have high := margin (w:=w) hp hf (by change F ≤ K*((w:ℤ)-p.t); omega)
    apply pay_if (by omega)
    have hB : 0 ≤ B := (bounds _ _ _ _ _).1
    unfold A charge
    rw [ite_eq_right left]
    have := payDepth high
    omega
  have dist : -m ≤ F-z ∧ F-z ≤ 2*m := by rw [delta]; exact short hp hr (by omega)
  by_cases far : m < F-z
  · have gt : 0 < (w:ℤ)-p.t := by
      by_contra! z'
      have := mul_nonpos_of_nonneg_of_nonpos hk.le z'
      omega
    have lz : 0 < z := by omega
    obtain ⟨hj,hj',hl,hl'⟩ := region (p:=p) hm ly.le lz.le (by omega : y+z < m*p.n)
    obtain ⟨co,ci,_⟩ := coordinates (p:=p) hm heq dx dy dz
    have long : idx m y F ≤ idx m y z + 4 := by
      have s₁ := idx_near hm y (show F ≤ (z+m)+m by omega)
      have s₂ := idx_near hm y (show z+m ≤ z+m by omega)
      omega
    have rhs : 0 ≤ B := (bounds _ _ _ _ _).1
    have rise : ∀ l, idx m y z ≤ l → l ≤ idx m y F →
        A-B ≤ ((w:ℤ)-p.t)*(p.den+slope T.P (y/m) l) := by
      intro l h₁ h₂
      apply le_trans (sub_le_self _ rhs)
      unfold A charge
      rw [ite_eq_left left,co,ci]
      exact wide hr (by omega) (by rw [← show F-z=3*(p.n:ℤ)*(w-(p.t:ℤ)) from delta];exact far)
        hj hj' hl hl' (by omega) (by omega) h₁ (by omega)
    have pay := sum_lower T.P hm y z F p.den (A-B) ((w:ℤ)-p.t) (by omega) rise
    apply le_of_mul_le_mul_left _ gt
    rw [delta] at pay
    linarith only [pay]
  by_cases lb : y+F < m*p.n
  case neg =>
    have high := margin (w:=w) hp hc (by change x ≤ K*((w:ℤ)-p.t); omega)
    apply pay_if (by omega)
    have near : F-z ≤ m := by omega
    have low : 1 ≤ min (p.cap:ℤ) u := by omega
    have here : A ≤ 2*((depth p:ℤ)*p.low) :=
      on_border bd hm dx lx ly left low (by omega) (by omega)
    have full : A ≤ p.budget := (bounds _ _ _ _ _).2
    unfold B charge
    rw [ite_eq_right lb]
    have := payDepth high
    omega
  have lz : 0 < z := by omega
  obtain ⟨hj,hj',hl,hl'⟩ := region (p:=p) hm ly.le lz.le (by omega : y+z < m*p.n)
  obtain ⟨_,_,ho,ho'⟩ := region (p:=p) hm ly.le lf.le lb
  obtain ⟨co,ci,ex⟩ := coordinates (p:=p) hm heq dx dy dz
  have feas := feasible_of hr hm hw' weight co ex
  have hA : A = T.G (ix p (y/m) (idx m y z)) (2*(y/m)+idx m y z%2) (min (p.cap:ℤ) u) := by
    unfold A charge; rw [ite_eq_left left,co,ci]
  have hB : B = T.G (y/m) (idx m y F) w := by
    unfold B charge; rw [ite_eq_left lb,show min (p.cap:ℤ) w = w by omega]
  have near : -m ≤ F-z ∧ F-z ≤ m := by omega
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

end E612.Odd.Mesh.Half
