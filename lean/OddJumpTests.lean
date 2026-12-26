import Odd.JumpFinish
open E612.Odd

#print axioms Jump.no_excess_slope
#print axioms Jump.Balance.added
#print axioms Jump.Balance.posted
#print axioms Jump.Balance.zeroed
#print axioms Jump.Balance.accumulate
#print axioms Jump.Balance.exclude
#print axioms Jump.Balance.shrink
#print axioms Jump.Balance.test42
#print axioms Jump.Balance.narrow42
#print axioms Jump.Balance.full42
#print axioms Jump.Balance.test199
#print axioms Jump.Balance.narrow199
#print axioms Jump.Balance.full199
#print axioms Jump.append
#print axioms Jump.mul
#print axioms Jump.drift
#print axioms Jump.leafBound
#print axioms Jump.partition
#print axioms Jump.lower
#print axioms Jump.window
#print axioms Jump.eight
#print axioms Jump.nine
#print axioms Jump.single
#print axioms Jump.total
#print axioms Jump.impossible
#print axioms Jump.reduction
#print axioms Jump.halves_iff
#print axioms Jump.of_halves
#print axioms Jump.of_mixed
#print axioms Jump.original_reduction
#print axioms Jump.no_common
#print axioms Jump.no_mesh
#print axioms Jump.unroll
#print axioms Jump.required
#print axioms Jump.price_iff_all
#print axioms Jump.dot_strict
#print axioms Jump.support
#print axioms Jump.bounded
#print axioms Jump.gap_eq
#print axioms Jump.vertices_iff
#print axioms Jump.vertices_all
#print axioms Cross.Strip.Slab.Gully.standard_control
#print axioms Cross.Strip.Slab.Gully.Control.smooth
#print axioms Cross.Strip.Slab.Gully.Control.right
#print axioms Cross.Strip.Slab.Gully.Control.up
#print axioms Cross.Strip.Slab.Gully.Control.slant
#print axioms Cross.Strip.Slab.Gully.Control.jump
#print axioms Cross.Strip.Slab.Gully.avg_swap
#print axioms Cross.Strip.Slab.Gully.Control.avg
#print axioms Cross.Strip.Slab.Gully.den_swap
#print axioms Cross.Strip.Slab.Gully.average_block
#print axioms Cross.Strip.Slab.Gully.swap_schedule
#print axioms Cross.Strip.Slab.Gully.swap_slot
#print axioms Cross.Strip.Slab.Gully.swap_tight
#print axioms Cross.Strip.Slab.Gully.HalfPlan.forward
#print axioms Cross.Strip.Slab.Gully.HalfPlan.block
#print axioms Cross.Strip.Slab.Gully.HalfPlan.claim
#print axioms Cross.Strip.Slab.Gully.half_iff
#print axioms Cross.Strip.Slab.Gully.some_half_iff
#print axioms Jump.path_mixed8_46
#print axioms Jump.excluded_mixed8_46
#print axioms Jump.full_mixed8_46
#print axioms Jump.path_mixed9_42
#print axioms Jump.excluded_mixed9_42
#print axioms Jump.full_mixed9_42
#print axioms Jump.path_mixed9_199
#print axioms Jump.excluded_mixed9_199
#print axioms Jump.full_mixed9_199
#print axioms Jump.no_t8k1r46
#print axioms Jump.no_t9k1r199
#print axioms Jump.no_t9k1r42
#print axioms Jump.no_t8k2r46
#print axioms Jump.no_t9k2r199
#print axioms Jump.no_t9k2r42
#print axioms Jump.no_t8k3r46
#print axioms Jump.no_t9k3r199
#print axioms Jump.no_t9k3r42
#print axioms Jump.no_t8k4r46
#print axioms Jump.no_t9k4r199
#print axioms Jump.no_t9k4r42

#print axioms Gully.kernel_count
#print axioms Gully.total_count

example : Jump.rejects ⟨8,1,46,85,3,5⟩ [] = false := by decide +kernel
example : Jump.rejects ⟨8,1,47,85,3,5⟩ Jump.t8k1r46 = false := by decide +kernel
example : Jump.rejects ⟨8,1,46,85,3,5⟩ [⟨46,0,0,1,14,5,1⟩] = false := by decide +kernel
example : Port.obstruction 46 55 8 (660,12) [] = false := by decide +kernel
example : ¬ Jump.Legal ⟨8,1,46,85,3,5⟩ ⟨46,11,105,1,14,1,1⟩ := by decide +kernel
example : Jump.Realizable ⟨8,1,46,85,3,5⟩ ⟨46,11,105,1,14,5,1⟩ := by decide +kernel
example : Cross.Strip.Slab.Gully.stopAt 4 4 16 25 = 16 := by decide +kernel
example : Cross.Strip.Slab.Gully.stopAt 5 4 16 25 = 25 := by decide +kernel
example : Gully.lookup 45 8 = .kernel true := by decide +kernel
example : Gully.lookup 46 8 = .c11 := by decide +kernel
example : Gully.lookup 85 8 = .c11 := by decide +kernel
example : Gully.lookup 86 8 = .kernel true := by decide +kernel
example : Gully.lookup 41 9 = .kernel true := by decide +kernel
example : Gully.lookup 42 9 = .c11 := by decide +kernel
example : Gully.lookup 192 9 = .c11 := by decide +kernel
example : Gully.lookup 193 9 = .kernel true := by decide +kernel
example : Gully.lookup 198 9 = .kernel true := by decide +kernel
example : Gully.lookup 199 9 = .block := by decide +kernel
example : Gully.lookup 455 9 = .block := by decide +kernel
example : Gully.lookup 456 9 = .kernel true := by decide +kernel
example : Gully.lookup 10 10 = .kernel false := by decide +kernel
example : Gully.lookup 11 10 = .kernel false := by decide +kernel
example : Gully.lookup 12 10 = .kernel true := by decide +kernel
example : Gully.lookup 10 11 = .kernel true := by decide +kernel
example : Gully.lookup 11 11 = .kernel true := by decide +kernel
example : Gully.lookup 15 11 = .kernel true := by decide +kernel
example : Gully.lookup 16 11 = .kernel false := by decide +kernel
