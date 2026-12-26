import Odd.AtlasMiniSix
import Odd.AtlasMiniSeven
import Odd.AtlasMiniOct
import Odd.AtlasMiniProof
import Odd.AtlasMove
import Odd.CrossSurface

namespace E612.Odd.Cross.Short
open Strip.Mesh
set_option maxHeartbeats 960000
variable {r d : ℕ} {m : Params} {fs : List T}

theorem size (hs : Small m) (hr : m.r≤r) (hd : d=m.t*(3*r-1)) (h : Sheet m fs) (x L : ℕ) :
    |price (pot fs) r x L| ≤ room r d x L := by
  have rr : (32:ℚ)≤r := by exact_mod_cast (rank32 hs).trans hr
  have nz : 0 < scale r := by unfold scale;linarith
  have lim₀ : lim m * scale r ≤ (d:ℚ)/2-16 := by
    have eq : d+m.t=3*m.t*r := by
      have hr₀ := (rank32 hs).trans hr
      rw [hd,Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_left m.t (show 1 ≤ 3*r by omega))];ring
    have E := (Nat.cast_inj (R:=ℚ)).mpr eq
    have R : (m.r:ℚ)≤r := by exact_mod_cast hr
    rcases hs with rfl|rfl|rfl <;>
      norm_num [lim,scale,height,six,seven,oct] at E R ⊢ <;> (have RQ := (Nat.cast_le (α:=ℚ)).mpr R; norm_num only [Nat.cast_ofNat] at RQ;linarith)
  have jump : 8*scale r*|pot fs (x/scale r) (L/scale r)| ≤ max 0 ((d:ℚ)/2-x-L-16) := by
    by_cases zero : pot fs (x/scale r) (L/scale r) = 0
    · rw [zero,abs_zero,mul_zero];exact le_max_left _ _
    have a := (h.budget (by positivity) (by positivity) zero).1
    have e := mul_le_mul_of_nonneg_left a nz.le
    simp only [loc] at e
    have x₁ : scale r*((x:ℚ)/scale r)=x := by field_simp
    have z₁ : scale r*((L:ℚ)/scale r)=L := by field_simp
    exact le_trans (by linarith only [e,x₁,z₁,lim₀]) (le_max_right _ _)
  unfold price room reserve
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((r:ℚ)+1)*(r*scale r))]
  linarith only [mul_le_mul_of_nonneg_left jump (show 0 ≤ ((r:ℚ)+1)*r by positivity)]

theorem result (hs : Small m) (hr : m.r≤r) (hd : d=m.t*(3*r-1)) (s : Sheet m fs) :
    Claim r d := by
  apply claim (t:=m.t) (F:=price (pot fs) r)
  refine ⟨(rank32 hs).trans hr,?_,hd,size hs hr hd s,?_⟩
  · rcases hs with rfl|rfl|rfl <;> decide
  intro L x y z R p q w run
  have h : Path m r d L x y z R p q w := ⟨run,hs,hr,hd⟩
  have nz := h.nz
  have step := h.along (s.walk (by positivity) (by positivity) (by positivity) (by positivity))
  simp only [point,arc,sub_self,sub_zero,zero_mul,zero_add,one_mul,add_zero] at step
  unfold price
  linarith only [mul_le_mul_of_nonneg_left step (show 0 ≤ 2*((r:ℚ)+1) by positivity)]

theorem six_claim (hr : 32 ≤ r) (hd : d=6*(3*r-1)) : Claim r d :=
  result (m:=six) (.inl rfl) hr hd
    (tiny_sheet (ns:=sixCells) (p:=sixPatch) (.inl rfl) sixFinite.2 sixBoundary)

theorem seven_claim (hr : 34 ≤ r) (hd : d=7*(3*r-1)) : Claim r d :=
  result (m:=seven) (.inr (.inl rfl)) hr hd
    (tiny_sheet (ns:=sevenCells) (p:=sevenPatch) (.inr (.inl rfl)) sevenFinite.2 sevenBoundary)

theorem eight_claim (hr : 115 ≤ r) (hd : d=8*(3*r-1)) : Claim r d :=
  result (m:=oct) (.inr (.inr rfl)) hr hd
    (tiny_sheet (ns:=octCells) (p:=octPatch) (.inr (.inr rfl)) octFinite.2 octBoundary)
end E612.Odd.Cross.Short
