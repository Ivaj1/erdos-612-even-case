import Odd.RimCovered

/-! Price-independent obstructions with the relaxed rim condition.
Repeat the small forbidden triples from WeaveEight and WeaveBound.
The old rank bounds use different safety conditions from the new
argument. Here only the active inequalities are needed. -/
namespace E612.Odd.Rim
open Hex (Plan)
open Joint (Spec single joint)
open Vary (Tariff Valid)
variable {ρ : Plan} {M : Tariff} {A R : Link.Codes}
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem floor_rank8 (ht : ρ.s.t = 8) (hp : Safe ρ) (paid : Vary.Paid ρ M)
    (ok : Valid ρ M Link.base8.P A R) : 8988 ≤ ρ.rank := by
  have small : joint ρ.s 15 1 < 3573 := by
    by_contra! reached
    have a : 89 ≤ single ρ.s 1 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
    have b : 520 ≤ single ρ.s 6 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
    have c : 2238 ≤ single ρ.s 15 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
    have d : 1054 ≤ joint ρ.s 1 6 := by unfold Joint.joint Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
    have e : 21228 ≤ joint ρ.s 6 15 := by unfold Joint.joint Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
    have x := (Vary.active ok (j:=89) (l:=1040) (u:=15) (w:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨by exact_mod_cast a, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact reached)⟩).1
    dsimp only at x
    rw [show 65536+Grid.slope Link.base8.P 89 1040 = 64232 by decide +kernel,ht] at x
    have y := (Vary.active ok (j:=520) (l:=4476) (u:=1) (w:=6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨by exact_mod_cast b, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact d)⟩).1
    dsimp only at y
    rw [show 65536+Grid.slope Link.base8.P 520 4476 = 53504 by decide +kernel,ht] at y
    have z := (Vary.active ok (j:=2238) (l:=178) (u:=6) (w:=15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨by exact_mod_cast c, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact e)⟩).1
    dsimp only at z
    rw [show 65536+Grid.slope Link.base8.P 2238 178 = 78872 by decide +kernel,ht] at z
    norm_num [Mesh.ix, Spec.params] at x y z
    omega
  have test := (hp.2.2.2.2.1 ⟨15,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide)).2
  change 17088*ρ.rank*15+2848*ρ.offset*16+8544*ρ.reach*15 <
    (9*ρ.s.t*ρ.rank+3*ρ.offset)*((joint ρ.s 15 1 / 1 + 1)*1) at test
  rw [ht, Nat.div_one, Nat.mul_one] at test
  have bnd := test.trans_le (Nat.mul_le_mul_left _ (show joint ρ.s 15 1 + 1 ≤ 3573 by omega))
  have off := hp.2.2.2.2.2.1
  have phase := hp.2.2.2.2.2.2
  have reach := paid.1
  omega

theorem floor_rank9 (ht : ρ.s.t = 9) (hp : Safe ρ) (paid : Vary.Paid ρ M)
    (ok : Valid ρ M Vary.Shift.plane A R) : 68799 ≤ ρ.rank := by
  have small : joint ρ.s 15 2 < 6336 := by
    by_contra! reached
    have a : 124 ≤ single ρ.s 2 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
    have b : 485 ≤ single ρ.s 8 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
    have c : 2237 ≤ single ρ.s 15 := by unfold Joint.single Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
    have d : 1964 ≤ joint ρ.s 2 8 := by unfold Joint.joint Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
    have e : 25179 ≤ joint ρ.s 8 15 := by unfold Joint.joint Joint.cap; apply le_trans _ (le_max_left _ _); rw [ht];decide
    have x := (Vary.active ok (j:=124) (l:=971) (u:=15) (w:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨by exact_mod_cast a, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact reached)⟩).1
    dsimp only at x
    rw [show 65536+Grid.slope Vary.Shift.plane 124 971 = 63712 by decide +kernel,ht] at x
    have y := (Vary.active ok (j:=485) (l:=4475) (u:=2) (w:=8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨by exact_mod_cast b, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact d)⟩).1
    dsimp only at y
    rw [show 65536+Grid.slope Vary.Shift.plane 485 4475 = 53130 by decide +kernel,ht] at y
    have z := (Vary.active ok (j:=2237) (l:=249) (u:=8) (w:=15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨by exact_mod_cast c, Or.inr (by norm_num [Mesh.ix, Spec.params]; exact e)⟩).1
    dsimp only at z
    rw [show 65536+Grid.slope Vary.Shift.plane 2237 249 = 79766 by decide +kernel,ht] at z
    norm_num [Mesh.ix, Spec.params] at x y z
    omega
  have test := (hp.2.2.2.2.1 ⟨15,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide)).2
  change 17088*ρ.rank*30+2848*ρ.offset*17+8544*ρ.reach*15 <
    (9*ρ.s.t*ρ.rank+3*ρ.offset)*((joint ρ.s 15 2 / 1 + 1)*1) at test
  rw [ht, Nat.div_one, Nat.mul_one] at test
  have bnd := test.trans_le (Nat.mul_le_mul_left _ (show joint ρ.s 15 2 + 1 ≤ 6336 by omega))
  have off := hp.2.2.2.2.2.1
  have phase := hp.2.2.2.2.2.2
  have reach := Vary.Shift.reach_floor ht paid ok
  omega

end E612.Odd.Rim
