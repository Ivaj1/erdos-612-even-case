import Odd.HexGrid

/-! The local inequalities are taken on the actual source and target
triangles. In particular, no continuity of the correction is assumed. -/
namespace E612.Odd.Hex
open Grid Mesh
open Joint (Sheet)
variable {ρ : Plan} {r c e f u w : ℕ} {a b g : ℤ}

def incoming (ρ : Plan) (w : ℕ) : ℤ :=
  if ρ.s.t ≤ w then 0 else 33423*((ρ.s.t:ℤ)-w)+ρ.s.credit w

def raw (ρ : Plan) (T : Sheet ρ.s) (r c e f u w : ℕ) (b g : ℤ) :=
  val (ρ:=ρ) T r c e u (-b-g) b - val (ρ:=ρ) T r e f w b g -
    8544*65536*((w:ℤ)-ρ.s.t)

set_option maxHeartbeats 5000000 in
theorem point (T : Sheet ρ.s) (hp : Safe ρ) (hr : ρ.rank ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w)
    (ha : -(ρ.radius:ℤ) ≤ a ∧ a ≤ ρ.radius)
    (hb : -(ρ.radius:ℤ) ≤ b ∧ b ≤ ρ.radius)
    (hg : -(ρ.radius:ℤ) ≤ g ∧ g ≤ ρ.radius)
    (abc : a+b+g=0) :
    let m := unit ρ.params r
    let x := trans ρ c a
    let y := trans ρ e b
    let F := trans ρ f g
    let z := F-8544*(w-(ρ.s.t:ℤ))
    let A := label T m x y u
    let B := label T m y F w
    raw ρ T r c e f u w b g = 8544*(A-B)-(elev T.P m y F-elev T.P m y z) ∧
    (36 ≤ w → raw ρ T r c e f u w b g ≤ 0) ∧
    (w < 36 →
      A-label T m y z w+ρ.s.credit w ≤ ((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) (idx m y z)) ∧
      A ≤ ρ.s.budget-incoming ρ w ∧ incoming ρ w ≤ B ∧
      (w < ρ.s.t → A-ρ.s.budget+ρ.s.credit w ≤
        ((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) (idx m y z)) ∧
        ρ.s.credit w-B ≤ ((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) (idx m y F)))) := by
  let m := unit ρ.params r
  let x := trans ρ c a
  let y := trans ρ e b
  let F := trans ρ f g
  let K := (8544:ℤ)
  let z := F-K*(w-(ρ.s.t:ℤ))
  have hk : 0 < K := by unfold K; positivity
  have hm : 0 < m := unit_pos hp.1 hr
  have heq : x+y+z=m*(ρ.params.n:ℤ) := by
    have h₀ : 2 ≤ ρ.rank := hp.1.2.1
    have e₁ : (c:ℤ)+e+f = ρ.s.t*(3*(r:ℤ)-1)+w := by
      rw [← show (↑(3*r-1:ℕ):ℤ)=3*(r:ℤ)-1 by omega]
      exact_mod_cast eq
    unfold z F x y trans K m Mesh.unit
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
  have delta : F-z = K*((w:ℤ)-ρ.s.t) := by unfold z; omega
  have rot := rotate hm T.cyclic heq dx dy dz
  let A := T.G (x/m) (idx m x y) (min (36:ℤ) u)
  let B := T.G (y/m) (idx m y F) (min (36:ℤ) w)
  have identity : raw ρ T r c e f u w b g =
      8544*(A-B)-(elev T.P m y F-elev T.P m y z) := by
    unfold raw val label
    rw [show -b-g=a by omega]
    change height T.P m x y + K*A - (height T.P m y F + K*B) -
      K*65536*((w:ℤ)-ρ.s.t) = _
    rw [rot]
    unfold elev z K
    ring
  refine ⟨identity,?_,?_⟩
  · have hA₀ : A ≤ ρ.s.budget := (T.G_bounds _ _ _).2
    have hB₀ : 0 ≤ B := (T.G_bounds _ _ _).1
    intro big
    rw [identity]
    unfold elev
    have ht := hp.2.1.2.1
    have hw₀ : 0 ≤ (w:ℤ)-ρ.s.t := by omega
    have pay := sum_lower T.P hm y z F 65536 33423 1 (by
        have := mul_nonneg hk.le hw₀; omega)
      (fun l _ _ => by simpa using (T.slope (y/m) l).1)
    have budget : (ρ.s.budget:ℤ) ≤ ((w:ℤ)-ρ.s.t)*33423 := by
      unfold Joint.Spec.budget; rw [Int.natCast_mul]
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [delta] at pay
    linarith only [pay,mul_le_mul_of_nonneg_left (hA₀.trans budget) hk.le,mul_nonneg hk.le hB₀]
  intro small
  have hA₀ : A ≤ ρ.s.budget := (T.G_bounds _ _ _).2
  have hB₀ : 0 ≤ B := (T.G_bounds _ _ _).1
  have tmax := hp.2.1.2.1
  have dx' := displaced hp ha.1 c
  have dy' := displaced hp hb.1 e
  have df' := displaced hp hg.1 f
  have lx : 0 < x := by unfold x; omega
  have ly : 0 < y := by unfold y; omega
  have lz : 0 < z := by unfold z F K; omega
  obtain ⟨hj,hj',hl,hl'⟩ := region (p:=ρ.params) hm ly.le lz.le (by linarith only [heq,lx] : y+z < m*(ρ.params.n:ℤ))
  obtain ⟨co,ci,ex⟩ := coordinates (p:=ρ.params) hm heq dx dy dz
  have feas := feasible hp hr hu hw (by omega) hw' weight ha.2 hb.2 hg.1 abc (x:=x) (y:=y) rfl rfl co ex
  have hA : A = T.G (ix ρ.s.params (y/m) (idx m y z)) (2*(y/m)+idx m y z%2) (min (36:ℤ) u) := by
    unfold A; change x/m = ix ρ.s.params (y/m) (idx m y z) at co; rw [co,ci]
  have hB : B = T.G (y/m) (idx m y F) w := by
    unfold B; rw [show min (36:ℤ) w = w by omega]
  have tr := T.transfer hj (by simpa [Plan.params] using hj') hl (by simpa [Plan.params] using hl')
    (by omega : (1:ℤ) ≤ min (36:ℤ) u) (by omega) hw (by omega) feas
  rw [← hA] at tr
  constructor
  · unfold label
    rw [show min (36:ℤ) w = w by omega]
    exact tr
  change A ≤ ρ.s.budget-incoming ρ w ∧ incoming ρ w ≤ B ∧
      (w < ρ.s.t → A-ρ.s.budget+ρ.s.credit w ≤
        ((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) (idx m y z)) ∧
        ρ.s.credit w-B ≤ ((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) (idx m y F)))
  unfold incoming
  split
  · omega
  · have lt : w < ρ.s.t := by omega
    have lf : 0 ≤ F := by unfold F; omega
    have ltF : y+F < m*ρ.params.n := by
      have e : F ≤ z := by unfold K at delta; omega
      linarith only [e,heq,lx]
    obtain ⟨_,_,hlF,hF⟩ := region (p:=ρ.params) hm ly.le lf ltF
    have endCheck := T.transfer hj (by simpa [Plan.params] using hj') hlF
      (by simpa [Plan.params] using hF) (by decide : (1:ℤ) ≤ 36) le_rfl hw (by omega)
      ⟨feas.1,Or.inl rfl⟩
    rw [← hB] at endCheck
    have fromB := (T.G_bounds (ix ρ.s.params (y/m) (idx m y F)) (2*(y/m)+idx m y F%2) 36).1
    have toA := (T.G_bounds (y/m) (idx m y z) w).2
    have low (l : ℤ) := mul_le_mul_of_nonpos_left (T.slope (y/m) l).1
      (show (w:ℤ)-ρ.s.t ≤ 0 by omega)
    constructor
    · linarith only [tr, toA, low (idx m y z)]
    constructor
    · linarith only [endCheck,fromB,low (idx m y F)]
    intro _
    constructor
    · linarith only [tr,toA]
    linarith only [endCheck,fromB]

end E612.Odd.Hex
