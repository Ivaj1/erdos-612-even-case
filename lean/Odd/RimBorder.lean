import Odd.RimPad

/-! Paired transfers at the rim. The endpoint separation is used
twice, once in face indices and once in physical coordinates. -/
namespace E612.Odd.Rim
open Grid Mesh
open Hex (Plan up orient)
open Joint (Sheet)
open Reserve (rate Extra)
open Vary (Tariff Fund)
set_option maxHeartbeats 7500000
set_option maxRecDepth 6000

variable {M : Tariff} {ρ : Plan} {r c e f u w : ℕ} {a b g g' : ℤ}

theorem border {p : Pad} {E : Extra} (T : Sheet ρ.s) (fit : Fund ρ M T E)
    (pd : FitsPad ρ M p) (bd : Border T p) (hc : 1 ≤ c) (he : 1 ≤ e) (hf : 1 ≤ f)
    (small : w < 36) (hp : Safe ρ) (hr : ρ.rank ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w)
    (ha : -(ρ.radius:ℤ) ≤ a ∧ a ≤ ρ.radius)
    (hb : -(ρ.radius:ℤ) ≤ b ∧ b ≤ ρ.radius)
    (hg : -(ρ.radius:ℤ) ≤ g ∧ g ≤ ρ.radius)
    (abc : a+b+g=0)
    (hg' : -(ρ.radius:ℤ) ≤ g' ∧ g' ≤ ρ.radius)
    (ha' : -(ρ.radius:ℤ) ≤ -b-g' ∧ -b-g' ≤ ρ.radius) :
    let m := Mesh.unit ρ.params r
    let x := Hex.trans ρ c a
    let y := Hex.trans ρ e b
    let F := Hex.trans ρ f g
    let z := F-8544*(w-(ρ.s.t:ℤ))
    let A := charge p T m x y u
    let W := Hex.trans ρ f g'
    let i := idx m y z
    let j := idx m y W
    let D := extra E (y/m)
    let I := orient (up ρ w)
    A-charge p T m y z w+M.credit w + D i w ≤
        ((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) i) ∧
    ∀ v : ℤ, w ≠ ρ.s.t → I i ≤ I v → I v ≤ I j → I j-I i ≤ 2 → W-z < m →
      A-charge p T m y W w+M.credit w+D v w-(M.toll w + rate ρ w*D v w) ≤
        min (((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) i)) (((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) j)) := by
  let m := Mesh.unit ρ.params r
  let x := Hex.trans ρ c a
  let y := Hex.trans ρ e b
  let F := Hex.trans ρ f g
  let K := (8544:ℤ)
  let z := F-K*(w-(ρ.s.t:ℤ))
  have hm : 0 < m := unit_pos hp.1 hr
  have heq : x+y+z=m*(ρ.params.n:ℤ) := by
    have h₀ : 2 ≤ ρ.rank := hp.1.2.1
    have e₁ : (c:ℤ)+e+f = ρ.s.t*(3*(r:ℤ)-1)+w := by
      rw [← show (↑(3*r-1:ℕ):ℤ)=3*(r:ℤ)-1 by omega]
      exact_mod_cast eq
    unfold z F x y Hex.trans K m Mesh.unit
    simp only [Plan.params, Nat.cast_ofNat]
    linarith only [congrArg (fun q => q*(2848:ℤ)) e₁,abc]
  have dx : 0 < x%m := congruence (phase hp a c) hm
  have dy : 0 < y%m := congruence (phase hp b e) hm
  have dz : 0 < z%m := by
    apply congruence _ hm
    have e₁ : x%3=1 := phase hp a c
    have e₂ : y%3=1 := phase hp b e
    have e₃ : m*(ρ.params.n:ℤ) = 3*((3*(ρ.s.t:ℤ)*r+ρ.offset)*2848) := by
      unfold m Mesh.unit Plan.params; push_cast; ring
    omega
  let A := T.G (x/m) (idx m x y) (min (36:ℤ) u)
  let W := Hex.trans ρ f g'
  have lx : 0 < x := positive hp ha.1 hc
  have ly : 0 < y := positive hp hb.1 he
  have lw : 0 < W := positive hp hg'.1 hf
  have sum : x+y+z=m*2848 := heq
  have nz : z ≠ 0 := by intro hz; rw [hz,Int.zero_emod] at dz; omega
  have trigger : z < 0 ∨ m*2848 ≤ y+W → 3*ρ.s.t+3+ρ.offset ≤ 3*w+3*ρ.reach := by
    have low {d h : ℤ} {v : ℕ} (hv : 1 ≤ v) (hd : -(ρ.radius:ℤ) ≤ d)
        (eqd : h = Hex.trans ρ v d) :
        8544 + 2848*(ρ.offset:ℤ) - 8544*ρ.reach ≤ h := by
      unfold Plan.radius at hd
      unfold Hex.trans at eqd
      omega
    have e : x+z=Hex.trans ρ c (-b-g')+W-8544*((w:ℤ)-ρ.s.t) := by
      unfold x z F W K Hex.trans
      omega
    have h1 := low hf hg.1 (h:=F) rfl
    have h2 := low hc ha'.1 rfl
    have h3 : z = F-8544*((w:ℤ)-ρ.s.t) := rfl
    omega
  have floor (ht : ρ.s.t < w) (l : ℤ) :
      ((w:ℤ)-ρ.s.t)*33423 ≤ ((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) l) :=
    mul_le_mul_of_nonneg_left (T.slope _ _).1 (by omega)
  have R (h : z < 0 ∨ m*2848 ≤ y+W) := pd.2 ⟨w,small⟩ (trigger h)
  dsimp only at R
  have hu' : (1:ℤ) ≤ min (36:ℤ) u := by omega
  have hw₀ : min (36:ℤ) w = w := by omega
  change charge p T m x y u-charge p T m y z w+M.credit w+extra E (y/m) (idx m y z) w ≤
      ((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) (idx m y z)) ∧
    ∀ v : ℤ, w ≠ ρ.s.t → orient (up ρ w) (idx m y z) ≤ orient (up ρ w) v →
      orient (up ρ w) v ≤ orient (up ρ w) (idx m y W) →
      orient (up ρ w) (idx m y W)-orient (up ρ w) (idx m y z) ≤ 2 → W-z < m →
      charge p T m x y u-charge p T m y W w+M.credit w+extra E (y/m) v w-
        (M.toll w + rate ρ w*extra E (y/m) v w) ≤
        min (((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) (idx m y z)))
          (((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) (idx m y W)))
  by_cases outside : z < 0
  · obtain ⟨ht,toll,rte,credit,_,entry⟩ := R (.inl outside)
    have neg : idx m y z < 0 := by
      have : z/m < 0 := (Int.ediv_lt_iff_lt_mul hm).mpr (by simpa using outside)
      unfold idx; split <;> omega
    have a0 : charge p T m x y u = p.q := ite_eq_right (by omega)
    have b0 : charge p T m y z w = p.q := ite_eq_right (by omega)
    rw [a0,b0,show extra E (y/m) (idx m y z) w = 0 from ite_eq_left neg]
    constructor
    · have : (M.credit w:ℤ) ≤ _ := credit.trans (floor ht (idx m y z))
      omega
    intro v _ hv hv' gap _
    have step : (extra E (y/m) v w:ℤ) ≤ rate ρ w*extra E (y/m) v w :=
      le_mul_of_one_le_left (by positivity) rte
    by_cases out : m*2848 ≤ y+W
    · rw [show charge p T m y W w = p.q from ite_eq_right (by omega)]
      have a := credit.trans (floor ht (idx m y z))
      have b := credit.trans (floor ht (idx m y W))
      exact le_min (by omega) (by omega)
    obtain ⟨hj,hj',hh,_⟩ := region (p:=ρ.params) hm ly.le lw.le (lt_of_not_ge out)
    have up' : up ρ w = true := decide_eq_true ht.le
    simp only [up',orient,ite_true] at gap
    have lower (l : ℤ) (hl : -2 ≤ l) (hl' : l ≤ 1) :=
      entry.trans (mul_le_mul_of_nonneg_left (bd.2 (y/m) l hj hj' hl hl')
        (show (0:ℤ) ≤ w-(ρ.s.t:ℤ) by omega))
    have a := lower (idx m y z) (by omega) (by omega)
    have b := lower (idx m y W) (by omega) (by omega)
    have := (bounds T pd.1 m y W w).1
    exact le_min (by omega) (by omega)
  have lz : 0 < z := by omega
  obtain ⟨hj,hj',hl,hl'⟩ := region (p:=ρ.params) hm ly.le lz.le (by linarith only [heq,lx] : y+z < m*(ρ.params.n:ℤ))
  obtain ⟨co,ci,ex⟩ := coordinates (p:=ρ.params) hm heq dx dy dz
  have feas := feasible hp hr hu hw small hw' weight ha.2 hb.2 hg.1 abc (x:=x) (y:=y) rfl rfl co ex
  have hA : A = T.G (ix ρ.s.params (y/m) (idx m y z)) (2*(y/m)+idx m y z%2) (min (36:ℤ) u) := by
    unfold A; change x/m = ix ρ.s.params (y/m) (idx m y z) at co; rw [co,ci]
  have tr := fit hj (by simpa [Plan.params] using hj') hl (by simpa [Plan.params] using hl')
    hu' (by omega) hw small feas
  rw [← hA] at tr
  rw [show charge p T m x y u = A from ite_eq_left (by omega)]
  constructor
  · rw [show charge p T m y z w = Hex.label T m y z w from ite_eq_left (by omega),
      show extra E (y/m) (idx m y z) w = E (y/m) (idx m y z) w from ite_eq_right (by omega)]
    unfold Hex.label
    rw [hw₀]
    exact tr.1
  intro v dif hv hv' gap sep
  by_cases out : m*2848 ≤ y+W
  · obtain ⟨ht,_,rte,_,exit,_⟩ := R (.inr out)
    have step : (extra E (y/m) v w:ℤ) ≤ rate ρ w*extra E (y/m) v w :=
      le_mul_of_one_le_left (by positivity) rte
    have row : x/m = 0 := Int.ediv_eq_zero_of_lt lx.le (by omega)
    obtain ⟨_,_,hx,hx'⟩ := region (p:=ρ.params) hm lx.le ly.le
      (by linarith only [heq,lz] : x+y < m*(ρ.params.n:ℤ))
    have top : A ≤ p.top := by
      unfold A
      rw [row] at hx' ⊢
      exact bd.1 _ _ hx (by simpa [Plan.params] using hx') hu' (by omega)
    rw [show charge p T m y W w = p.q from ite_eq_right (by omega)]
    have a := exit.trans (floor ht (idx m y z))
    have b := exit.trans (floor ht (idx m y W))
    exact le_min (by omega) (by omega)
  obtain ⟨_,_,hlW,hW⟩ := region (p:=ρ.params) hm ly.le lw.le (lt_of_not_ge out)
  have nv : ¬v < 0 := by unfold orient at hv hv'; split_ifs at hv hv' <;> omega
  rw [show charge p T m y W w = Hex.label T m y W w from ite_eq_left (by omega),
      show extra E (y/m) v w = E (y/m) v w from ite_eq_right nv]
  unfold Hex.label
  rw [hw₀]
  exact tr.2 (idx m y W) v dif hlW (by simpa [Plan.params] using hW) hv hv' gap

end E612.Odd.Rim
