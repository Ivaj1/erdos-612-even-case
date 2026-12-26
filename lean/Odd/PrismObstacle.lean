import Odd.LinkIntervals

/-! A limitation for every Sheet with these three slopes, independent
of the credit, correction bounds and choice of endpoint estimates.
The test cycle lies in an inflated admissibility mask. It is not a
period of the graph problem. -/
namespace E612.Odd.Prism
open Joint (Spec Sheet single joint)
open Hex (Plan Safe)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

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

theorem rank_obstruction {ρ : Plan} (hp : Safe ρ) (ht : ρ.s.t = 9) (T : Sheet ρ.s)
    (same : T.P = Link.base9.P) :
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

end E612.Odd.Prism
