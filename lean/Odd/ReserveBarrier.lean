import Odd.ReserveTest
import Odd.LinkIntervals

/-! A limitation of the fixed T9 surface and the R12 inequalities.
No monotonicity of labels, common leaf encoding or particular search
algorithm is assumed. This is not a lower bound on graph diameter. -/
namespace E612.Odd.Reserve
open Hex Grid
open Link (Codes)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def fixed (J O L : ℕ) (b : ℤ) : Plan := ⟨Joint.T9.cfg,J,O,L,b⟩

theorem barrier (J O L : ℕ) (b : ℤ) (hJ : J ≤ 325)
    (hb : b / (8544*area (fixed J O L b)) ≤ 22) (A R : Codes) :
    ¬Valid (fixed J O L b) Link.base9 A R := by
  intro ok
  let ρ := fixed J O L b
  let G := Link.read ρ A
  let X := fun j l w => (extra R j l w:ℤ)
  let S := fun j l => 65536+Grid.slope Link.base9.P j l
  have s₀ : S 37 3670 = 69710 := by decide +kernel
  have s₁ : S 975 74 = 50762 := by decide +kernel
  have s₂ : S 1835 1950 = 76136 := by decide +kernel
  have s₃ : S 1835 1951 = 64354 := by decide +kernel
  have p := (active ok (j:=37) (l:=3670) (u:=14) (w:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by change Joint.admits Joint.T9.cfg 37 3670 14 1; unfold Joint.admits; decide +kernel)).1
  have q := (active ok (j:=975) (l:=74) (u:=13) (w:=14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by change Joint.admits Joint.T9.cfg 975 74 13 14; unfold Joint.admits; decide +kernel)).1
  have z := active ok (j:=1835) (l:=1950) (u:=1) (w:=13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by change Joint.admits Joint.T9.cfg 1835 1950 1 13; unfold Joint.admits; decide +kernel)
  have v := active ok (j:=975) (l:=73) (u:=13) (w:=14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by change Joint.admits Joint.T9.cfg 975 73 13 14; unfold Joint.admits; decide +kernel)
  have r := z.1
  have a := (le_min_iff.mp (v.2 1 1 (by change 14 ≠ 9;decide) (by change (0:ℤ) ≤ 74;decide)
    (by change (74:ℤ) < 5695-2*975;decide) (by decide))).2
  have c := (le_min_iff.mp (z.2 1 0 (by change 13 ≠ 9;decide) (by change (0:ℤ) ≤ 1951;decide)
    (by change (1951:ℤ) < 5695-2*1835;decide) (by decide))).2
  have cf : (fixed J O L b).s = Joint.T9.cfg := rfl
  have cp : Joint.T9.cfg.credit 1 = 422 := by decide +kernel
  have cq : Joint.T9.cfg.credit 14 = 100 := by decide +kernel
  have cr : Joint.T9.cfg.credit 13 = 84 := by decide +kernel
  have ct : Joint.T9.cfg.t = 9 := rfl
  have cn : Joint.T9.cfg.params.n = 2848 := rfl
  norm_num only [cf,cp,cq,cr,ct,cn,Mesh.ix,orient,up,
    show (fixed J O L b).s.t = 9 by rfl,show (fixed J O L b).s.params.n = 2848 by rfl]
    at p q r a c
  change G 975 74 14+422-G 37 3670 1+X 37 3670 1 ≤ -8*S 37 3670 at p
  change G 1835 1950 13+100-G 975 74 14+X 975 74 14 ≤ 5*S 975 74 at q
  change G 37 3670 1+84-G 1835 1950 13+X 1835 1950 13 ≤ 4*S 1835 1950 at r
  change G 1835 1951 13+100-G 975 74 14+X 975 74 14-
      (Link.toll ρ 14+rate ρ 14*X 975 74 14) ≤ 5*S 975 74 at a
  change G 37 3670 1+84-G 1835 1951 13+X 1835 1950 13-
      (Link.toll ρ 13+rate ρ 13*X 1835 1950 13) ≤ 4*S 1835 1951 at c
  have r₁ : rate ρ 14 ≤ 65 := by change (↑(J/5):ℤ) ≤ 65;omega
  have r₂ : rate ρ 13 ≤ 81 := by change (↑(J/4):ℤ) ≤ 81;omega
  let D := b / (8544*area ρ)
  have db : D ≤ 22 := hb
  have f₁ : Link.toll ρ 14 ≤ 20406 := by
    norm_num only [Link.toll,show ρ.s=Joint.T9.cfg by rfl,ct,cq,show Joint.T9.cfg.distance 14 = 5 by decide, ite_false]
    change 3*(J:ℤ)*(100+D*5)/10-69 ≤ 20406
    have z := mul_le_mul_of_nonneg_left (by omega : 100+D*5 ≤ 210) (by omega : 0 ≤ 3*(J:ℤ))
    omega
  have f₂ : Link.toll ρ 13 ≤ 20893 := by
    norm_num only [Link.toll,show ρ.s=Joint.T9.cfg by rfl,ct,cr,show Joint.T9.cfg.distance 13 = 4 by decide, ite_false]
    change 3*(J:ℤ)*(84+D*4)/8-69 ≤ 20893
    have z := mul_le_mul_of_nonneg_left (by omega : 84+D*4 ≤ 172) (by omega : 0 ≤ 3*(J:ℤ))
    omega
  have nn (j l w) : 0 ≤ X j l w := Int.natCast_nonneg _
  have localCost : X 975 74 14 + X 1835 1950 13 ≤ 68 := by
    linarith only [p,q,r,s₀,s₁,s₂,nn 37 3670 1]
  have farCost : 5761 ≤ 64*X 975 74 14 + 80*X 1835 1950 13 := by
    linarith only [p,a,c,s₀,s₁,s₃,nn 37 3670 1,f₁,f₂,
      mul_le_mul_of_nonneg_right r₁ (nn 975 74 14),mul_le_mul_of_nonneg_right r₂ (nn 1835 1950 13)]
  linarith only [localCost,farCost,nn 975 74 14]

end E612.Odd.Reserve
