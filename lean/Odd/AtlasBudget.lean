import Odd.AtlasSlope
/-! Height bounds by barycentric interpolation. -/
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 4800000
def profile (s : Params) := s=eight ∨ s=nine ∨ s=middle
def height (s : Params) : ℕ := if s.t=6 then 840 else if s.t=7 then 1002 else 1185
def lim (s : Params) : ℚ := if s.r<193 then (height s:ℚ)/100 else if s.t=8 then 292/25 else if s.r=3000 then 14-133/3000 else 14-22/1600
def lim' (s : Params) : ℚ := if s.r<193 then (height s:ℚ)/100 else if s.t=8 then 292/25 else if s.r=3000 then 27/2-61/3000 else 27/2-171/16000
def cut (s : Params) : ℚ := if s.r<193 then (if s.t=6 then 8 else if s.t=7 then 10 else 11) else if s.t=8 then 23/2 else 66/5
def safe (s : Params) (y : V) (h : ℚ) :=
  8*|h| ≤ lim s-y.x-y.z ∧ 8*|h| ≤ lim' s-y.x-y.z/2 ∧ 8*|h| ≤ lim' s-y.x/2-y.z
structure NodeOK (s : Params) (a : V) : Prop where
  dom : inside a
  strict : a.x+a.z < 80
  diag : a.x=a.z → a.h=0
  cap : safe s a a.h

variable {s : Params} {a : Point} {f : T} {y : V}
theorem safe_node (hs : profile s) (v : vertex s a=true) : NodeOK s (node a) := by
  let m := (a.h-unit)+(unit-a.h)
  have ex : |(node a).h| ≤ (m:ℚ)/unit := by
    have e1 : (a.h:ℚ)≤(m:ℚ)+unit := by exact_mod_cast (show a.h≤ m+unit by unfold m;omega)
    have e2 : (unit:ℚ)≤(m:ℚ)+a.h := by exact_mod_cast (show unit≤ m+a.h by unfold m;omega)
    simp only [node,unit] at e1 e2 ⊢
    push_cast at e1 e2 ⊢
    rw [abs_le]
    constructor <;> linarith
  simp only [vertex,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    decide_eq_true_eq] at v
  obtain ⟨⟨d,k⟩,v⟩ := v
  have dz : (node a).z≤(node a).x := by
    exact (div_le_div_iff_of_pos_right (by norm_num [unit] : (0:ℚ)<unit)).mpr (by exact_mod_cast d)
  have z : 0≤(node a).z := by simp only [node,unit];positivity
  have a0 : (node a).x=(node a).z → (node a).h=0 := by
    intro e
    have eq : a.z=a.x := by
      have u := (div_left_inj₀ (show (unit:ℚ)≠0 by norm_num [unit])).mp e.symm
      exact_mod_cast u
    have m0 : a.h=unit := by simp [eq] at k;omega
    simp [node,m0]
  have C : safe s (node a) (node a).h := by
    change |(node a).h| ≤ _ at ex
    rcases hs with rfl|rfl|rfl
    · norm_num [eight] at v
      have u : (100:ℚ)*(a.x+a.z+8*(m:ℚ))≤1168*unit := by exact_mod_cast v
      simp only [safe,lim,lim',eight,↓reduceIte,node,unit] at ex z u ⊢
      push_cast at ex z u ⊢
      refine ⟨?_,?_,?_⟩ <;> linarith
    · norm_num [nine] at v
      have u := (Nat.cast_le (α:=ℚ)).mpr v.1
      have t := (Nat.cast_le (α:=ℚ)).mpr v.2
      simp only [safe,lim,lim',nine,node,unit,m,↓reduceIte] at ex dz u t ⊢
      push_cast at ex dz u t ⊢
      refine ⟨?_,?_,?_⟩ <;> linarith
    · norm_num [middle] at v
      have u := (Nat.cast_le (α:=ℚ)).mpr v.1
      have t := (Nat.cast_le (α:=ℚ)).mpr v.2
      simp only [safe,lim,lim',middle,node,unit,m] at ex dz u t ⊢
      push_cast at ex dz u t ⊢
      refine ⟨?_,?_,?_⟩ <;> linarith
  have u : lim s<80 := by rcases hs with rfl|rfl|rfl <;> norm_num [lim,eight,nine,middle]
  have r : (node a).x+(node a).z<80 := by linarith only [u,C.1,abs_nonneg (node a).h]
  exact ⟨⟨z,dz,r.le⟩,r,a0,C⟩

theorem abs_bary (r : f.Bary y) :
    |f.atP y| ≤ f.α y*|f.a.h|+f.β y*|f.b.h|+f.γ y*|f.c.h| := by
  unfold T.atP
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  simp only [abs_mul,abs_of_nonneg r.a,abs_of_nonneg r.b,abs_of_nonneg r.c,le_refl]

theorem bary_safe (r : f.Bary y) (a : NodeOK s f.a) (b : NodeOK s f.b) (c : NodeOK s f.c) :
    safe s y (f.atP y) := by
  have u := abs_bary r
  have l := congrArg (fun x => x*lim s) r.sum
  have k := congrArg (fun x => x*lim' s) r.sum
  refine ⟨?_,?_,?_⟩
  · linarith only [r.X,r.Z,u,l,mul_le_mul_of_nonneg_left a.cap.1 r.a,
      mul_le_mul_of_nonneg_left b.cap.1 r.b,mul_le_mul_of_nonneg_left c.cap.1 r.c]
  · linarith only [r.X,r.Z,u,k,mul_le_mul_of_nonneg_left a.cap.2.1 r.a,
      mul_le_mul_of_nonneg_left b.cap.2.1 r.b,mul_le_mul_of_nonneg_left c.cap.2.1 r.c]
  · linarith only [r.X,r.Z,u,k,mul_le_mul_of_nonneg_left a.cap.2.2 r.a,
      mul_le_mul_of_nonneg_left b.cap.2.2 r.b,mul_le_mul_of_nonneg_left c.cap.2.2 r.c]

theorem diag_term {u : ℚ} {v : V} (h : NodeOK s v) (e : u*v.x=u*v.z) : u*v.h=0 := by
  rcases mul_eq_mul_left_iff.mp e with d|d
  · rw [h.diag d,mul_zero]
  · rw [d,zero_mul]

theorem bary_diag (r : f.Bary y) (a : NodeOK s f.a) (b : NodeOK s f.b) (c : NodeOK s f.c)
    (e : y.x=y.z) : f.atP y=0 := by
  have u := mul_le_mul_of_nonneg_left a.dom.2.1 r.a
  have v := mul_le_mul_of_nonneg_left b.dom.2.1 r.b
  have w := mul_le_mul_of_nonneg_left c.dom.2.1 r.c
  unfold T.atP
  rw [diag_term (u:=f.α y) a (by linarith [r.X,r.Z]),diag_term (u:=f.β y) b (by linarith [r.X,r.Z]),
    diag_term (u:=f.γ y) c (by linarith [r.X,r.Z])]
  norm_num
end E612.Odd.Cross.Strip.Mesh
