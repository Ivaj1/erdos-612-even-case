import OddInfinite

/-! Inspect the statements, transitive dependencies, both sides of
each certificate cutoff, nonmonotone cases and the residual interface. -/
namespace E612.Odd
open Ranges
#print Claim
#print Eventual
#check @sixth
#check @seventh
#check @eighth
#check @ninth
#check @large_degree
#check @large_asymptotic
#check @finite_pending
#check @large_iff
#check @through_fifteen
#check @large_range
#check @low_pending
#check @high_pending
#check @medium_pending
#check @large_pending
#check @verdict_some
#check @verdict_none
#check @resolve_original
#check @resolve_eventual
#check @explicit_sharp
#print axioms relax_iff
#print axioms odd_iff
#print axioms eppt_ii
#print axioms switches
#print axioms Mesh.Data.Checked.sound
#print axioms Mesh.step
#print axioms Mesh.from_sound
#print axioms Mesh.claim
#print axioms Mesh.Fast.take_ok
#print axioms Mesh.Fast.compare
#print axioms Mesh.Fast.local_step
#print axioms Mesh.Fast.sound
#print axioms Mesh.Fast.claim
#print axioms WindowT6.verified
#print axioms WindowT6.tail
#print axioms PackedT7.verified
#print axioms PackedT7.tail
#print axioms Mesh.Fast.Slide.row_eq
#print axioms Mesh.Still.transfer
#print axioms Mesh.Still.total_marks
#print axioms Mesh.Still.feasible_shift
#print axioms Mesh.Still.move
#print axioms Mesh.Still.reserve_sum
#print axioms Mesh.Still.block_move
#print axioms Mesh.Still.step
#print axioms Mesh.Still.claim
#print axioms StillT8.verified
#print axioms StillT8.tail
#print axioms Mesh.Still.Slots.row_eq
#print axioms Mesh.Wide.claim
#print axioms Adaptive.mask
#print axioms Adaptive.test_rule
#print axioms Adaptive.flat_ok
#print axioms Adaptive.Rule.reverse
#print axioms Adaptive.leaf_ok
#print axioms Adaptive.node_ok
#print axioms Adaptive.every
#print axioms Adaptive.G_rule
#print axioms Adaptive.cycle
#print axioms Adaptive.all_slopes
#print axioms Adaptive.chart_ok
#print axioms Adaptive.dimension
#print axioms Adaptive.verified_claim
#print axioms Adaptive.anchored
#print axioms Adaptive.allRows
#print axioms ninth
#print axioms first_nine
#print axioms large_except_nine
#print axioms large_degree
#print axioms large_asymptotic
#print axioms pending_bounds
#print axioms finite_pending
#print axioms eighth
#print axioms first_eight
#print axioms large_iff
#print axioms sixth
#print axioms seventh
#print axioms first_six
#print axioms first_seven
#print axioms through_fifteen
#print axioms extra_true
#print axioms mem_pending
#print axioms low_pending
#print axioms high_pending
#print axioms medium_pending
#print axioms large_pending
#print axioms large_range
#print axioms verdict_none
#print axioms verdict_some
#print axioms uses_search
#print axioms same
#print axioms resolve_iff
#print axioms resolve_original
#print axioms resolve_eventual
#print axioms resolve_sharp
#print axioms explicit_sharp

example : resolve 10 10 = false ∧ resolve 10 11 = true ∧
    resolve 11 10 = false ∧ resolve 11 11 = true ∧ resolve 12 10 = true := by decide +kernel
example : verdict 13 4 = some true ∧ verdict 15 9 = some true ∧
    verdict 16 6 = none ∧ verdict 16 9 = none := by decide +kernel
example : verdict 379 6 = none ∧ verdict 380 6 = some true ∧
    verdict 3261 7 = none ∧ verdict 3262 7 = some true := by decide +kernel
example : verdict 1024 10 = some false ∧ verdict 1024 9 = none ∧
    verdict 1000000000 7 = some true ∧ verdict 1000000000 8 = none := by decide +kernel
example : Claim 380 6834 := sixth (by decide)
example : Claim 3262 68495 := seventh (by decide)
example : Eventual 380 6834 := by
  rw [resolve_eventual (by decide) (by decide) (by decide)]
  decide +kernel
example : Eventual 3262 68495 := by
  rw [resolve_eventual (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Eventual 1024 30710 := by
  rw [resolve_eventual (by decide) (by decide) (by decide)]
  decide +kernel
example : 8 ∈ Ranges.pending 3262 := (medium_pending (r:=3262) (t:=8) (by decide)).mpr (by decide)
example : Claim 22746249319417 545909983666000 := eighth (by decide)
example : Eventual 22746249319417 545909983666000 := by
  rw [resolve_eventual (by decide) (by decide) (by decide)]
  decide +kernel
example : verdict 22746249319416 8 = none ∧ verdict 22746249319417 8 = some true ∧
    verdict 22746249319417 9 = none ∧ verdict 22746249319417 10 = some false := by decide +kernel
example : 9 ∈ Ranges.pending 22746249319417 := (large_pending (r:=22746249319417) (t:=9) (by decide)).mpr (by decide)
example : ¬Claim 1024 (10*3071) := large_false (t:=10) (by decide) (by decide)

example : Claim 553313207425537 14939456600489490 := ninth (by decide)
example : Eventual 553313207425537 14939456600489490 := by
  rw [resolve_eventual (by decide) (by decide) (by decide)]
  decide +kernel
example : verdict 553313207425536 9 = none ∧ verdict 553313207425537 9 = some true ∧
    verdict 553313207425537 10 = some false := by decide +kernel
example : ¬ Claim 553313207425537 (10*(3*553313207425537-1)) :=
  fun h => (by decide : ¬ 10 ≤ 9) ((large_iff (r:=553313207425537) (t:=10) (by decide) (by decide)).mp h)

end E612.Odd
