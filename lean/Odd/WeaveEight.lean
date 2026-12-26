import Odd.LinkIntervals
import Odd.VaryTest

/-! The t = 8 analogue of PrismObstacle, for every Sheet with these three slopes, independent
of the credit, correction bounds and choice of endpoint estimates.
The test cycle lies in an inflated admissibility mask. It is not a
period of the graph problem. -/
namespace E612.Odd.Vary.Eight
open Joint (Spec Sheet single joint)
open Hex (Plan Safe)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem cap_limit {s : Spec} (ht : s.t = 8) (T : Sheet s)
    (h₀ : 65536+Grid.slope T.P 89 1040 = 64232)
    (h₁ : 65536+Grid.slope T.P 520 4476 = 53504)
    (h₂ : 65536+Grid.slope T.P 2238 178 = 78872) :
    joint s 15 1 < 3573 := by
  by_contra! reached
  have a : 89 ≤ single s 1 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
  have b : 520 ≤ single s 6 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
  have c : 2238 ≤ single s 15 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
  have d : 1054 ≤ joint s 1 6 := by unfold Joint.joint Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
  have e : 21228 ≤ joint s 6 15 := by unfold Joint.joint Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
  have x := T.transfer (j:=89) (l:=1040) (u:=15) (w:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by exact_mod_cast a, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact reached)⟩
  have y := T.transfer (j:=520) (l:=4476) (u:=1) (w:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by exact_mod_cast b, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact d)⟩
  have z := T.transfer (j:=2238) (l:=178) (u:=6) (w:=15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by exact_mod_cast c, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact e)⟩
  rw [h₀,ht] at x
  rw [h₁,ht] at y
  rw [h₂,ht] at z
  norm_num [Mesh.ix, Spec.params] at x y z
  omega

theorem rank_obstruction {ρ : Plan} (hp : Safe ρ) (ht : ρ.s.t = 8) (T : Sheet ρ.s)
    (same : T.P = Link.base8.P) :
    34849*ρ.offset + 128160*ρ.reach < 936*ρ.rank := by
  have small := cap_limit ht T (by rw [same];decide +kernel)
    (by rw [same];decide +kernel) (by rw [same];decide +kernel)
  have test := (hp.2.2.2.2.1 ⟨15,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide)).2
  change 17088*ρ.rank*15+2848*ρ.offset*16+8544*ρ.reach*15 <
    (9*ρ.s.t*ρ.rank+3*ρ.offset)*((joint ρ.s 15 1 / 1 + 1)*1) at test
  rw [ht, Nat.div_one, Nat.mul_one] at test
  have bnd := test.trans_le (Nat.mul_le_mul_left _ (show joint ρ.s 15 1 + 1 ≤ 3573 by omega))
  omega

theorem rank_floor {ρ : Plan} {M : Tariff} {A R : Link.Codes} (ht : ρ.s.t = 8)
    (hp : Safe ρ) (paid : Paid ρ M) (en : Enough ρ M)
    (ok : Valid ρ M Link.base8.P A R) : 12004 ≤ ρ.rank := by
  have h := rank_obstruction hp ht (replace Link.base8 en ok) rfl
  have off := hp.2.2.2.2.2.1
  rw [ht] at off
  have := paid.1
  omega

end E612.Odd.Vary.Eight
