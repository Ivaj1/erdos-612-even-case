import Odd.VaryFloor
import Odd.WeaveVertex9

/-! A second limitation for the *modified* surface, using the three
admissibility tests of PrismObstacle together with another crossing. -/
namespace E612.Odd.Vary.Shift
open Hex Grid
open Link (Codes)
open Reserve (rate extra)
open Joint (Spec Sheet single joint)
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def plane := Adaptive.plane Weave.Rated.U9.vals
variable {ρ : Plan} {M : Tariff} {A R : Codes}

private theorem cap_limit {s : Spec} (ht : s.t = 9) (T : Sheet s)
    (h₀ : 65536+Grid.slope T.P 124 971 = 63712)
    (h₁ : 65536+Grid.slope T.P 485 4475 = 53130)
    (h₂ : 65536+Grid.slope T.P 2237 249 = 79766) :
    joint s 15 2 < 6336 := by
  by_contra! reached
  have a : 124 ≤ single s 2 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
  have b : 485 ≤ single s 8 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
  have c : 2237 ≤ single s 15 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
  have d : 1964 ≤ joint s 2 8 := by unfold Joint.joint Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
  have e : 25179 ≤ joint s 8 15 := by unfold Joint.joint Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
  have x := T.transfer (j:=124) (l:=971) (u:=15) (w:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by exact_mod_cast a, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact reached)⟩
  have y := T.transfer (j:=485) (l:=4475) (u:=2) (w:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by exact_mod_cast b, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact d)⟩
  have z := T.transfer (j:=2237) (l:=249) (u:=8) (w:=15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by exact_mod_cast c, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact e)⟩
  rw [h₀,ht] at x
  rw [h₁,ht] at y
  rw [h₂,ht] at z
  norm_num [Mesh.ix, Spec.params] at x y z
  omega

private theorem rank_obstruction {ρ : Plan} (hp : Safe ρ) (ht : ρ.s.t = 9) (T : Sheet ρ.s)
    (same : T.P = plane) :
    216384*ρ.reach + 2323232 < 576*ρ.rank := by
  have small := cap_limit ht T (by rw [same];decide +kernel)
    (by rw [same];decide +kernel) (by rw [same];decide +kernel)
  have test := (hp.2.2.2.2.1 ⟨15,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide)).2
  change 17088*ρ.rank*30+2848*ρ.offset*17+8544*ρ.reach*15 <
    (9*ρ.s.t*ρ.rank+3*ρ.offset)*((joint ρ.s 15 2 / 1 + 1)*1) at test
  rw [ht, Nat.div_one, Nat.mul_one] at test
  have bnd := test.trans_le (Nat.mul_le_mul_left _ (show joint ρ.s 15 2 + 1 ≤ 6336 by omega))
  have off := hp.2.2.2.2.2.1
  rw [ht] at off
  omega

theorem crossing9 (ht : ρ.s.t = 9) (ok : Valid ρ M plane A R)
    (small : ρ.reach ≤ 182) : 14774 + 45*total M ≤ charge M := by
  let G := Link.read ρ A
  let X := fun j l w => (extra R j l w:ℤ)
  let S := fun j l => 65536+Grid.slope plane j l
  have s₀ : S 96 2862 = 69418 := by decide +kernel
  have s₁ : S 1320 192 = 47354 := by decide +kernel
  have s₂ : S 1431 2640 = 79836 := by decide +kernel
  have s₃ : S 1431 2641 = 67480 := by decide +kernel
  have first := active ok (j:=96) (l:=2862) (u:=14) (w:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (allow9 ht _ _ _ _ (by decide) (by decide))
  have p := first.1
  have q := (active ok (j:=1320) (l:=192) (u:=13) (w:=14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (allow9 ht _ _ _ _ (by decide) (by decide))).1
  have z := active ok (j:=1431) (l:=2640) (u:=1) (w:=13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (allow9 ht _ _ _ _ (by decide) (by decide))
  have v := active ok (j:=1320) (l:=191) (u:=13) (w:=14)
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
  change G 1320 192 14+M.credit 1-G 96 2862 1+X 96 2862 1 ≤ -8*S 96 2862 at p
  change G 1431 2640 13+M.credit 14-G 1320 192 14+X 1320 192 14 ≤ 5*S 1320 192 at q
  change G 96 2862 1+M.credit 13-G 1431 2640 13+X 1431 2640 13 ≤ 4*S 1431 2640 at r
  change G 1431 2641 13+M.credit 14-G 1320 192 14+X 1320 192 14-
      (M.toll 14+rate ρ 14*X 1320 192 14) ≤ 5*S 1320 192 at a
  change G 96 2862 1+M.credit 13-G 1431 2641 13+X 1431 2640 13-
      (M.toll 13+rate ρ 13*X 1431 2640 13) ≤ 4*S 1431 2641 at c
  change G 1320 192 14+M.credit 1-G 96 2862 1+X 96 2862 1-
      (M.toll 1+rate ρ 1*X 96 2862 1) ≤ -8*S 96 2862 at d
  have r₀ : rate ρ 1 ≤ 22 := by simp only [rate,Joint.Spec.distance,ht];omega
  have r₁ : rate ρ 14 ≤ 36 := by simp only [rate,Joint.Spec.distance,ht];omega
  have r₂ : rate ρ 13 ≤ 45 := by simp only [rate,Joint.Spec.distance,ht];omega
  let Y := X 96 2862 1 + X 1320 192 14 + X 1431 2640 13
  have nn (j l w) : 0 ≤ X j l w := Int.natCast_nonneg _
  have near : total M + Y ≤ 770 := by
    unfold total Y
    linarith only [p,q,r,s₀,s₁,s₂]
  have far : 47884 + 2*total M ≤ charge M + 43*Y := by
    unfold total charge Y
    linarith only [d,q,r,a,c,s₀,s₁,s₂,s₃,nn 96 2862 1,nn 1320 192 14,
      mul_le_mul_of_nonneg_right r₀ (nn 96 2862 1),
      mul_le_mul_of_nonneg_right r₁ (nn 1320 192 14),
      mul_le_mul_of_nonneg_right r₂ (nn 1431 2640 13)]
  omega

theorem reach_floor (ht : ρ.s.t = 9) (paid : Paid ρ M) (ok : Valid ρ M plane A R) :
    183 ≤ ρ.reach := by
  by_contra! h
  have := price_bound ht paid 683 (by unfold Plan.radius; omega)
  have := crossing9 ht ok (by omega)
  have := local_ceiling ht ok (by decide +kernel)
  omega

theorem rank_floor (sl : ∀ j l, 33423 ≤ 65536+Grid.slope plane j l ∧
    65536+Grid.slope plane j l ≤ 131071) (ht : ρ.s.t = 9) (hp : Safe ρ) (paid : Paid ρ M) (en : Enough ρ M)
    (ok : Valid ρ M plane A R) : 72781 ≤ ρ.rank := by
  have hr := reach_floor ht paid ok
  let T : Joint.Sheet ρ.s :=
    { P := plane
      G := Link.read ρ A
      P_bounds := Adaptive.plane_limits _
      cyclic := Adaptive.cycle _
      slope := sl
      G_bounds := by
        intros
        unfold Link.read
        exact ⟨by positivity, by exact_mod_cast min_le_left _ _⟩
      transfer := by
        intro j l u w hj hj' hl hl' hu hu' hw hw' adm
        have t := (Vary.active ok hj hj' hl hl' hu hu' hw hw' adm).1
        have b : ρ.s.credit w ≤ M.credit w := en ⟨w,hw'⟩ hw
        dsimp only at t
        omega }
  have rank := rank_obstruction hp ht T rfl
  omega

end E612.Odd.Vary.Shift
