import Odd.AtlasTrace
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 960000

inductive Walk (s : Params) (P : ℚ → ℚ → ℚ) (x z u v : ℚ) : ℚ → ℚ → Prop
  | piece {l h a b : ℚ} (lo : 0 ≤ l) (ord : l ≤ h) (hi : h ≤ 1)
      (ctl : guard s (loc (arc x u l) (arc z v l)) a b)
      (tangent : point P x z u v h - point P x z u v l =
        (h-l)*(a*(u-x)+b*(v-z))) : Walk s P x z u v l h
  | join {l m h : ℚ} :
      Walk s P x z u v l m → Walk s P x z u v m h → Walk s P x z u v l h

theorem Sheet.walk {s : Params} {fs : List T} (h : Sheet s fs)
    {x z u v : ℚ} (hx : 0≤x) (hz : 0≤z) (hu : 0≤u) (hv : 0≤v) :
    Walk s (pot fs) x z u v 0 1 := by
  let i := loc x z
  let j := loc u v
  let W := Walk s (pot fs) x z u v
  let R := fun p q => ∀ l k, 0≤l → l≤k → k≤1 → p=mix i j l → q=mix i j k → W l k
  have join : ∀ p q t, 0≤t → t≤1 → R p (mix p q t) → R (mix p q t) q → R p q := by
    intro p q t lt ut A B l k lo ord hi e d
    subst p;subst q
    have r : l≤arc l k t := by unfold arc;linarith [mul_le_mul_of_nonneg_left ord lt]
    have w : arc l k t≤k := by
      unfold arc;linarith [mul_le_mul_of_nonneg_left ord (sub_nonneg.mpr ut)]
    exact .join (A l _ lo r (w.trans hi) rfl (mix_twice _ _ _ _ _))
      (B _ k (lo.trans r) w hi (mix_twice _ _ _ _ _) rfl)
  have nn (t : ℚ) (l : 0≤t) (r : t≤1) : firstQ (mix i j t) :=
    ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr r) hx) (mul_nonneg l hu),
      add_nonneg (mul_nonneg (sub_nonneg.mpr r) hz) (mul_nonneg l hv)⟩
  have small : ∀ p q, stable (cuts fs) p q → R p q := by
    intro p q ok l k lo ord hi e d
    subst p;subst q
    obtain ⟨a,b,t,y⟩ := h.piece (nn _ lo (ord.trans hi)) (nn _ (lo.trans ord) hi) ok
    apply Walk.piece lo ord hi t
    unfold point
    simp only [mix,loc,i,j] at y
    simp only [i,j,loc]
    rw [y]
    unfold arc;ring
  exact subdivide _ _ join small (mix i j 0) (mix i j 1) 0 1 le_rfl zero_le_one le_rfl rfl rfl
end E612.Odd.Cross.Strip.Mesh
