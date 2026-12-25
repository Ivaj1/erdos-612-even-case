import Odd.ReturnBorder
import Odd.ReturnReach
import Odd.HexClaim

/-! Both boundary crossings use their own guaranteed interior segment.
On a long step with both endpoints inside, retain the destination label. -/
namespace E612.Odd.Mesh.Return
open Grid Half
open Lip (bound_local localRise)
variable {p : Params} {T : Data p} {r c e u w f X d : ℕ}

set_option maxHeartbeats 8500000 in
theorem step (h : Sound T) (bd : exitTest T X) (back : entryTest T X)
    (ok : compatible p X d) (wide : p.t+d < p.cap → Long T d) (hp : Geometry p) (hr : p.rank ≤ r)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hf : 1 ≤ f) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (hw' : e ≤ 2*r*w) (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = p.t*(3*r-1)+w) :
    potential T X r c e u + 3*(p.n:ℤ)*p.den*p.t ≤ potential T X r e f w + 3*(p.n:ℤ)*p.den*w := by
  let m := unit p r
  let x := pos p c
  let y := pos p e
  let z := m*p.n-x-y
  let F := pos p f
  let K := 3*(p.n:ℤ)
  have hn := hp.1.1
  have hk : 0 < K := by unfold K; positivity
  have hm : 0 < m := Half.unit_pos hp hr
  have heq : x+y+z=m*p.n := by unfold z; omega
  have dx : 0 < x%m := congruence (Half.congr hp c) hm
  have dy : 0 < y%m := congruence (Half.congr hp e) hm
  have dz : 0 < z%m := by
    apply congruence _ hm
    have e₁ := Half.congr hp c
    have e₂ := Half.congr hp e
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
  let A := price T X m x y (min (p.cap:ℤ) u)
  let B := price T X m y F (min (p.cap:ℤ) w)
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
  · have hA : A ≤ p.budget := (bounds T ok.1 _ _ _ _).2
    have hB : 0 ≤ B := (bounds T ok.1 _ _ _ _).1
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
  have long_pay : p.t ≤ w → d ≤ w-p.t → (d:ℤ)*p.low ≤ ((w:ℤ)-p.t)*p.low := by
    intro ht' e
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have short_if : w-p.t < d → F-z ≤ m := by
    intro hw₀
    have top : 3*(p.n:ℤ)*(↑(d-1:ℕ):ℤ) ≤ unit p p.rank := by
      unfold unit; exact_mod_cast ok.2.2.2
    have ge : unit p p.rank ≤ m := by
      unfold m unit
      exact add_le_add_left (mul_le_mul_of_nonneg_left (by omega) (by positivity)) _
    rw [delta]
    exact (mul_le_mul_of_nonneg_left (by omega : (w:ℤ)-p.t ≤ (↑(d-1:ℕ):ℤ)) hk.le).trans
      (top.trans ge)
  by_cases left : x+y < m*p.n
  case neg =>
    have high := Half.margin (w:=w) hp hf (by change F ≤ K*((w:ℤ)-p.t); omega)
    have hA : A = X := by unfold A price; rw [ite_eq_right left]
    have hB : 0 ≤ B := (bounds T ok.1 _ _ _ _).1
    by_cases long : d ≤ w-p.t
    · have enough : (X:ℤ) ≤ (d:ℤ)*p.low := by exact_mod_cast ok.2.1
      have := long_pay (by omega) long
      exact pay_if (by omega) (by omega)
    by_cases inside : y+F < m*p.n
    case neg =>
      have hb : B = X := by unfold B price; rw [ite_eq_right inside]
      have hh := mul_nonneg (show 0 ≤ (w:ℤ)-p.t by omega) (Int.natCast_nonneg p.low)
      exact pay_if (by omega) (by omega)
    have lt : F < m := by
      have de : 0 < F%m := congruence (Half.congr hp f) hm
      have le := short_if (by omega)
      have l : F ≤ m := by omega
      rcases l.eq_or_lt with a|a
      · rw [a,Int.emod_self] at de; omega
      exact a
    let b := F - ((3+(p.h:ℤ))*p.n-1)
    have near : b ≤ F := by
      have := mul_nonneg (Int.natCast_nonneg p.h) (Int.natCast_nonneg p.n)
      unfold b
      linarith
    have lb : 0 < b := by
      have af : (p.n:ℤ) ≤ p.n*(f:ℤ) := le_mul_of_one_le_right (by omega) (by omega)
      unfold b F pos
      linarith
    obtain ⟨hj,hj',_,_⟩ := region (p:=p) hm ly.le lf.le inside
    obtain ⟨_,_,hl,_⟩ := region (p:=p) hm ly.le lb.le (by omega : y+b < m*p.n)
    obtain ⟨_,_,_,hl'⟩ := region (p:=p) hm ly.le lf.le inside
    have index : idx m y F ≤ 1 := by
      have row := Int.ediv_eq_zero_of_lt lf.le lt
      unfold idx; split <;> omega
    have last := sum_lower T.P hm y b F p.den (startRise T (y/m).toNat) 1 near
      (fun l lo hi => by rw [one_mul];exact entry_rise h.grid hp hj hj' (by omega) (by omega) (by omega))
    have first := sum_lower T.P hm y z b p.den p.low 1 (by omega)
      (fun l _ _ => by rw [one_mul]; exact Data.GridOK.gradient h.grid hp.1 _ _)
    have credit := entry_pay h.grid back hp high (by omega) hm ly lf inside lt
    have hb : B = price T X m y F w := by unfold B; rw [min_eq_right (by omega)]
    rw [← hb,← hA] at credit
    rw [show F-b=(3+(p.h:ℤ))*p.n-1 by unfold b;omega] at last
    have tail : b-z = K*((w:ℤ)-p.t)-((3+(p.h:ℤ))*p.n-1) := by unfold b;omega
    rw [tail] at first
    unfold K at *
    linarith only [credit,first,last]
  have dist : -m ≤ F-z ∧ F-z ≤ 2*m := by rw [delta]; exact Half.short hp hr (by omega)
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
    have bigStep : d ≤ w-p.t := by by_contra! e; have := short_if e;omega
    by_cases rb : y+F < m*p.n
    case neg =>
      have hb : B = X := by unfold B price; rw [ite_eq_right rb]
      have hA : A ≤ p.budget := (bounds T ok.1 _ _ _ _).2
      have enough : (p.budget:ℤ) ≤ X+(d:ℤ)*p.low := by exact_mod_cast ok.2.2.1
      have := long_pay (by omega) bigStep
      exact pay_if (by omega) (by omega)
    obtain ⟨_,_,ho,ho'⟩ := region (p:=p) hm ly.le lf.le rb
    have rise : ∀ l, idx m y z ≤ l → l ≤ idx m y F →
        A-B ≤ ((w:ℤ)-p.t)*(p.den+slope T.P (y/m) l) := by
      intro l h₁ h₂
      unfold A B price
      rw [ite_eq_left left,co,ci,ite_eq_left rb,show min (p.cap:ℤ) w = w by omega]
      exact along (wide (by omega)) h.grid hp.1 (by omega) (by omega)
        hj hj' hl hl' (by omega) (by omega) h₁ h₂ long ho'
    have pay := sum_lower T.P hm y z F p.den (A-B) ((w:ℤ)-p.t) (by omega) rise
    apply le_of_mul_le_mul_left _ gt
    rw [delta] at pay
    linarith only [pay]
  by_cases lb : y+F < m*p.n
  case neg =>
    have high := Half.margin (w:=w) hp hc (by change x ≤ K*((w:ℤ)-p.t); omega)
    have near : F-z ≤ m := by omega
    have inside : x < m := by
      have : x ≤ m := by omega
      rcases this.eq_or_lt with h|h
      · rw [h,Int.emod_self] at dx;omega
      exact h
    have row : x/m = 0 := Int.ediv_eq_zero_of_lt lx.le inside
    have lz : 0 < z := by omega
    let b := z + ((3+(p.h:ℤ))*p.n-1)
    have Half.short₁ : z ≤ b := by
      have := mul_nonneg (Int.natCast_nonneg p.h) (Int.natCast_nonneg p.n)
      unfold b
      linarith
    have Half.short₂ : b < z+x := by
      have ax : (p.n:ℤ) ≤ p.n*(c:ℤ) := le_mul_of_one_le_right (by omega) (by omega)
      unfold b x pos
      linarith
    obtain ⟨hj,hj',hl,_⟩ := region (p:=p) hm ly.le lz.le (by omega : y+z < m*p.n)
    obtain ⟨_,_,_,hl'⟩ := region (p:=p) hm ly.le (by omega : 0 ≤ b) (by omega : y+b < m*p.n)
    have co := (coordinates (p:=p) hm heq dx dy dz).1
    rw [row] at co
    unfold ix at co
    have first := sum_lower T.P hm y z b p.den (localRise T (y/m).toNat) 1 Half.short₁
      (fun l lo hi => by rw [one_mul];exact bound_local h.grid hp hj hj' (by omega) (by omega) (by omega))
    have last := sum_lower T.P hm y b F p.den p.low 1 (by omega)
      (fun l _ _ => by rw [one_mul]; exact Data.GridOK.gradient h.grid hp.1 _ _)
    have start := border_pay h.grid bd hp hm dx lx ly left
      (show 1 ≤ min (p.cap:ℤ) u by omega) (by omega) inside.le
    have hb : B = X := by unfold B price; rw [ite_eq_right lb]
    have scale := mul_le_mul_of_nonneg_left (payDepth high) hk.le
    rw [show b-z=(3+(p.h:ℤ))*p.n-1 by unfold b;omega] at first
    have tail : F-b = K*((w:ℤ)-p.t)-((3+(p.h:ℤ))*p.n-1) := by unfold b;omega
    rw [tail] at last
    rw [hb]
    unfold A K at *
    linarith only [start,scale,first,last]
  have lz : 0 < z := by omega
  obtain ⟨hj,hj',hl,hl'⟩ := region (p:=p) hm ly.le lz.le (by omega : y+z < m*p.n)
  obtain ⟨_,_,ho,ho'⟩ := region (p:=p) hm ly.le lf.le lb
  obtain ⟨co,ci,ex⟩ := coordinates (p:=p) hm heq dx dy dz
  have feas := feasible_of hr hm hw' weight co ex
  have hA : A = T.G (ix p (y/m) (idx m y z)) (2*(y/m)+idx m y z%2) (min (p.cap:ℤ) u) := by
    unfold A price; rw [ite_eq_left left,co,ci]
  have hB : B = T.G (y/m) (idx m y F) w := by
    unfold B price; rw [ite_eq_left lb,show min (p.cap:ℤ) w = w by omega]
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


theorem sufficient (h : Sound T) (bd : exitTest T X) (back : entryTest T X)
    (ok : compatible p X d) (wide : p.t+d < p.cap → Long T d)
    (hp : Geometry p) (hr : p.rank ≤ r) : Claim r (p.t*(3*r-1)) := by
  have hr₂ := hp.2.1.trans hr
  by_contra neg
  obtain ⟨n,_,a,hword,bad,_⟩ := (Scalar.width_iff hr₂ hp.2.2.1 rfl).mp neg
  let u := Scalar.excess (p.t*(3*r-1)) n a
  let P (i : ℕ) := potential T X r (a i) (a (i+1)) (u i)
  have per : Function.Periodic P n := by
    intro i
    unfold P u
    rw [show i+n+1=i+1+n by omega,hword.pa i,hword.pa (i+1),hword.pu i]
  have hk : 0 < 3*(p.n:ℤ)*p.den := by
    have := hp.1.1
    have := hp.2.2.2.1
    positivity
  apply (not_lt_of_ge (Hex.sum_caps hk P per hword.pu (t:=p.t) ?_)) ((Phase.deficit hr₂ rfl hword).mp bad)
  intro i
  exact step h bd back ok wide hp hr (hword.live i) (hword.live (i+1)) (hword.live (i+2))
    (hword.full i) (hword.full (i+1)) ((Hex.relax hword).bound i)
    (by exact_mod_cast hword.pair i) (hword.eq i)

end E612.Odd.Mesh.Return
