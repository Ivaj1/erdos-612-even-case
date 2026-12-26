import Odd.VaryTest
import Odd.HexLimits
import Odd.PrismObstacle

/-! The binding tests for a short average can be combined even with
signed tariffs. This bound concerns the fixed T9 heights only. -/
namespace E612.Odd.Vary
open Hex Grid
open Link (Codes)
open Reserve (rate extra)
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

variable {ρ : Plan} {M : Tariff} {A R : Codes}

def total (M : Tariff) : ℤ := M.credit 1 + (M.credit 13 : ℤ) + M.credit 14
def charge (M : Tariff) : ℤ := 2*M.toll 1+M.toll 13+M.toll 14

/-- Weights 5, 5 and 4 cancel the bias because 5(-8)+5(4)+4(5)=0. -/
theorem price_bound (ht : ρ.s.t = 9) (paid : Paid ρ M) (K : ℤ)
    (small : 5*(3*(ρ.radius:ℤ)+2) ≤ 4*K*2848) :
    10 * charge M + 2720 ≤ K * total M := by
  have p := paid.2.2.2 ⟨1,by decide⟩ (by decide)
  have q := paid.2.2.2 ⟨13,by decide⟩ (by decide)
  have r := paid.2.2.2 ⟨14,by decide⟩ (by decide)
  norm_num [fee,ticks,Joint.Spec.distance,ht] at p q r
  let D := (2*(ρ.radius:ℤ)+1)*2848
  have pos : 0 < D := by unfold D; positivity
  have sum : D*(8544*20*charge M+80*585888) ≤ 8544*area ρ*(5*total M) := by
    unfold D charge total
    have n : 0 ≤ area ρ * M.credit 14 := by unfold area; positivity
    linarith only [p,q,r,n]
  have ratio : 10*area ρ ≤ 4*K*D := by
    have a := small
    have h := mul_le_mul_of_nonneg_left a (show 0 ≤ 2*(ρ.radius:ℤ)+1 by positivity)
    unfold D
    linarith only [h,Limits.ratio ρ]
  have cap := mul_le_mul_of_nonneg_right ratio (show 0 ≤ total M by unfold total; positivity)
  by_contra! hn
  have h := mul_lt_mul_of_pos_left hn pos
  linarith only [sum,cap,h,pos]

theorem weighted (ht : ρ.s.t = 9) (paid : Paid ρ M) (small : ρ.reach ≤ 190) :
    10 * charge M + 2720 ≤ 713 * total M :=
  price_bound ht paid 713 (by unfold Plan.radius; omega)

/-- Membership via the infinite-rank term alone. -/
theorem allow9 {s : Joint.Spec} (ht : s.t = 9) (j l u : ℤ) (w : ℕ)
    (a : j ≤ (↑(5696*w/27 : ℕ) : ℤ))
    (b : (2847-j-l/2-l%2)*w+j*u+l%2*min u w ≤ (↑(5696*(u.toNat*w)/27 : ℕ) : ℤ)) :
    Joint.admits s j l u w := by
  unfold Joint.admits Joint.single Joint.joint Joint.cap
  simp only [ht,Mesh.ix,Joint.Spec.params]
  exact ⟨a.trans (by exact_mod_cast le_max_left _ _),Or.inr
    (b.trans (by exact_mod_cast le_max_left _ _))⟩

theorem local_ceiling {P : Surface} (ht : ρ.s.t = 9) (ok : Valid ρ M P A R)
    (sum : -8*(65536+slope P 28 3660)+5*(65536+slope P 1830 1978)+
      4*(65536+slope P 989 56) = 640) : total M ≤ 640 := by
  have p := (active ok (j:=28) (l:=3660) (u:=13) (w:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (allow9 ht _ _ _ _ (by decide) (by decide))).1
  have q := (active ok (j:=1830) (l:=1978) (u:=1) (w:=14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (allow9 ht _ _ _ _ (by decide) (by decide))).1
  have r := (active ok (j:=989) (l:=56) (u:=14) (w:=13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (allow9 ht _ _ _ _ (by decide) (by decide))).1
  norm_num only [Mesh.ix,ht,show ρ.s.params.n = 2848 by rfl] at p q r
  unfold total
  linarith only [p,q,r,sum,Int.natCast_nonneg (extra R 28 3660 1),
    Int.natCast_nonneg (extra R 1830 1978 14),Int.natCast_nonneg (extra R 989 56 13)]

theorem ceiling9 (ht : ρ.s.t = 9) (ok : Valid ρ M Link.base9.P A R) :
    total M ≤ 640 := local_ceiling ht ok (by decide +kernel)

theorem crossing9 (ht : ρ.s.t = 9) (ok : Valid ρ M Link.base9.P A R)
    (small : ρ.reach ≤ 190) : 15450 + 47*total M ≤ charge M := by
  let G := Link.read ρ A
  let X := fun j l w => (extra R j l w:ℤ)
  let S := fun j l => 65536+Grid.slope Link.base9.P j l
  have s₀ : S 37 3670 = 69710 := by decide +kernel
  have s₁ : S 975 74 = 50762 := by decide +kernel
  have s₂ : S 1835 1950 = 76136 := by decide +kernel
  have s₃ : S 1835 1951 = 64354 := by decide +kernel
  have first := active ok (j:=37) (l:=3670) (u:=14) (w:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (allow9 ht _ _ _ _ (by decide) (by decide))
  have p := first.1
  have q := (active ok (j:=975) (l:=74) (u:=13) (w:=14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (allow9 ht _ _ _ _ (by decide) (by decide))).1
  have z := active ok (j:=1835) (l:=1950) (u:=1) (w:=13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (allow9 ht _ _ _ _ (by decide) (by decide))
  have v := active ok (j:=975) (l:=73) (u:=13) (w:=14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (allow9 ht _ _ _ _ (by decide) (by decide))
  have r := z.1
  have a := (le_min_iff.mp (v.2 1 1 (by omega) (by norm_num [up,orient,ht])
    (by norm_num [up,orient,ht]) (by decide))).2
  have c := (le_min_iff.mp (z.2 1 0 (by omega) (by norm_num [up,orient,ht])
    (by norm_num [up,orient,ht]) (by decide))).2
  have d := (le_min_iff.mp (first.2 0 0 (by omega)
    (by norm_num [up,orient,ht]) (by norm_num [up,orient,ht]) (by decide))).1
  norm_num only [Mesh.ix,orient,up,ht,show ρ.s.params.n = 2848 by rfl] at p q r a c d
  change G 975 74 14+M.credit 1-G 37 3670 1+X 37 3670 1 ≤ -8*S 37 3670 at p
  change G 1835 1950 13+M.credit 14-G 975 74 14+X 975 74 14 ≤ 5*S 975 74 at q
  change G 37 3670 1+M.credit 13-G 1835 1950 13+X 1835 1950 13 ≤ 4*S 1835 1950 at r
  change G 1835 1951 13+M.credit 14-G 975 74 14+X 975 74 14-
      (M.toll 14+rate ρ 14*X 975 74 14) ≤ 5*S 975 74 at a
  change G 37 3670 1+M.credit 13-G 1835 1951 13+X 1835 1950 13-
      (M.toll 13+rate ρ 13*X 1835 1950 13) ≤ 4*S 1835 1951 at c
  change G 975 74 14+M.credit 1-G 37 3670 1+X 37 3670 1-
      (M.toll 1+rate ρ 1*X 37 3670 1) ≤ -8*S 37 3670 at d
  have r₀ : rate ρ 1 ≤ 23 := by simp only [rate,Joint.Spec.distance,ht];omega
  have r₁ : rate ρ 14 ≤ 38 := by simp only [rate,Joint.Spec.distance,ht];omega
  have r₂ : rate ρ 13 ≤ 47 := by simp only [rate,Joint.Spec.distance,ht];omega
  let Y := X 37 3670 1 + X 975 74 14 + X 1835 1950 13
  have nn (j l w) : 0 ≤ X j l w := Int.natCast_nonneg _
  have near : total M + Y ≤ 674 := by
    unfold total Y
    linarith only [p,q,r,s₀,s₁,s₂]
  have far : 45780 + 2*total M ≤ charge M + 45*Y := by
    unfold total charge Y
    linarith only [d,q,r,a,c,s₀,s₁,s₂,s₃,nn 37 3670 1,nn 975 74 14,
      mul_le_mul_of_nonneg_right r₀ (nn 37 3670 1),
      mul_le_mul_of_nonneg_right r₁ (nn 975 74 14),
      mul_le_mul_of_nonneg_right r₂ (nn 1835 1950 13)]
  omega

theorem reach_floor (ht : ρ.s.t = 9) (paid : Paid ρ M) (ok : Valid ρ M Link.base9.P A R) :
    191 ≤ ρ.reach := by
  by_contra! h
  have := weighted ht paid (by omega)
  have := crossing9 ht ok (by omega)
  have := ceiling9 ht ok
  omega

/-- This proof strategy cannot reach the smaller ranks with the current heights,
even allowing a completely different tariff for every excess. -/
theorem rank_floor (ht : ρ.s.t = 9) (hp : Safe ρ) (paid : Paid ρ M) (en : Enough ρ M)
    (ok : Valid ρ M Link.base9.P A R) : 75786 ≤ ρ.rank := by
  have hr := reach_floor ht paid ok
  have rank := Prism.rank_obstruction hp ht (replace Link.base9 en ok) rfl
  omega

end E612.Odd.Vary
