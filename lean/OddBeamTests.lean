import OddBeam
open E612.Odd

#print axioms Cross.Strip.Mesh.Beam.certify
#print axioms Cross.Strip.Mesh.Beam.Surface.budget
#print axioms Cross.Strip.Mesh.Beam.Segment.move_at
#print axioms Cross.Strip.Mesh.Beam.Segment.along
#print axioms Cross.Strip.Mesh.Beam.octavo
#print axioms Cross.Strip.Mesh.Beam.size8
#print axioms Cross.Strip.Mesh.Beam.result8
#print axioms Cross.Strip.Mesh.Beam.size9
#print axioms Cross.Strip.Mesh.Beam.result9
#print axioms Cross.Strip.Mesh.Beam.join
#print axioms Cross.Strip.Mesh.Beam.close
#print axioms Cross.Strip.Mesh.Beam.assemble
#print axioms Cross.Strip.Mesh.Beam.fit8
#print axioms Cross.Strip.Mesh.Beam.fit9
#print axioms Cross.Strip.Mesh.Beam.smallTests
#print axioms Cross.Strip.Mesh.Beam.smallBoundary
#print axioms Cross.Strip.Mesh.Beam.largeTests
#print axioms Cross.Strip.Mesh.Beam.largeBoundary
#print axioms Cross.Strip.Mesh.Beam.eight
#print axioms Cross.Strip.Mesh.Beam.nine
#print axioms Cross.Strip.Mesh.Beam.Barrier.certified
#print axioms Cross.Strip.Mesh.Beam.Barrier.impossible
#print axioms Cross.Strip.Fixed.half_iff
#print axioms Cross.Strip.Fixed.symmetric
#print axioms Cross.Strip.Fixed.audit197
#print axioms Cross.Strip.Fixed.audit549
#print axioms Cross.Strip.Fixed.separate
#print axioms Cross.Strip.Fixed.short_block
#print axioms Cross.Strip.Fixed.degree_bound
#print axioms Cross.Strip.Fixed.reduce
#print axioms Cross.Strip.Fixed.expand
#print axioms Cross.Strip.Fixed.reduced_iff
#print axioms Cross.Strip.Fixed.Tape.recover
#print axioms Cross.Strip.Fixed.Tape.claim
#print axioms Table.Flex.reserve
#print axioms Table.Flex.move
#print axioms Table.Flex.graph
#print axioms Table.Flex.checked24_8
#print axioms Table.Flex.checked24_9
#print axioms Table.Flex.checked25_8
#print axioms Table.Flex.checked25_9
#print axioms Table.Flex.checked26_8
#print axioms Table.Flex.checked26_9
#print axioms Table.Flex.checked27_8
#print axioms Table.Flex.checked27_9
#print axioms Table.Flex.checked28_8
#print axioms Table.Flex.checked28_9
#print axioms Table.Flex.checked29_8
#print axioms Table.Flex.checked29_9
#print axioms Table.Flex.checked30_8
#print axioms Table.Flex.checked30_9
#print axioms Table.Flex.checked31_8
#print axioms Table.Flex.checked31_9
#print axioms Table.Flex.checked32_8
#print axioms Table.Flex.checked32_9
#print axioms Beam.low8
#print axioms Beam.low9
#print axioms Beam.explicit_iff
#print axioms Beam.kernel_iff
#print axioms Beam.kernel_answer
#print axioms Beam.original
#print axioms Beam.asymptotic
#print axioms Beam.complete_tail
#print axioms Beam.tail_eventual
#print axioms Beam.complete_initial
#print axioms Beam.other_columns
#print axioms Beam.through_seven
#print axioms Beam.pending_iff
#print axioms Beam.conditional
#print axioms Beam.conditional_eventual
#print axioms Beam.finite_reduction
#print axioms Beam.block_inventory
#print axioms Beam.reduced_pending
#print axioms Beam.block_count
#print axioms Beam.individual_count
#print axioms Beam.total_count
#print axioms Beam.kernel_count
#print axioms Beam.algorithm
#print axioms Beam.admissible
#print axioms Beam.finite_test

open Beam

example : lookup 23 8 = .kernel true := by decide +kernel
example : lookup 24 8 = .kernel true := by decide +kernel
example : lookup 32 8 = .kernel true := by decide +kernel
example : lookup 33 8 = .c11 := by decide +kernel
example : lookup 88 8 = .c11 := by decide +kernel
example : lookup 89 8 = .kernel true := by decide +kernel
example : lookup 114 8 = .kernel true := by decide +kernel
example : lookup 115 8 = .kernel true := by decide +kernel
example : lookup 192 8 = .kernel true := by decide +kernel
example : lookup 193 8 = .kernel true := by decide +kernel
example : lookup 549 8 = .kernel true := by decide +kernel
example : lookup 550 8 = .kernel true := by decide +kernel
example : lookup 1599 8 = .kernel true := by decide +kernel
example : lookup 1600 8 = .kernel true := by decide +kernel
example : lookup 23 9 = .kernel true := by decide +kernel
example : lookup 24 9 = .kernel true := by decide +kernel
example : lookup 32 9 = .kernel true := by decide +kernel
example : lookup 33 9 = .c11 := by decide +kernel
example : lookup 88 9 = .c11 := by decide +kernel
example : lookup 89 9 = .c11 := by decide +kernel
example : lookup 114 9 = .c11 := by decide +kernel
example : lookup 115 9 = .c11 := by decide +kernel
example : lookup 192 9 = .c11 := by decide +kernel
example : lookup 193 9 = .block := by decide +kernel
example : lookup 549 9 = .block := by decide +kernel
example : lookup 550 9 = .kernel true := by decide +kernel
example : lookup 1599 9 = .kernel true := by decide +kernel
example : lookup 1600 9 = .kernel true := by decide +kernel
example : evaluate 2 999 = true := by decide +kernel
example : evaluate 3 21 = true := by decide +kernel
example : evaluate 3 22 = false := by decide +kernel
example : evaluate 7 13 = true := by decide +kernel
example : evaluate 7 14 = false := by decide +kernel
example : evaluate 9 10 = true := by decide +kernel
example : evaluate 10 10 = false := by decide +kernel
example : evaluate 10 11 = true := by decide +kernel
example : evaluate 11 10 = false := by decide +kernel
example : evaluate 11 11 = true := by decide +kernel
example : evaluate 12 10 = true := by decide +kernel
example : evaluate 13 10 = false := by decide +kernel
example : evaluate 15 11 = true := by decide +kernel
example : evaluate 16 11 = false := by decide +kernel
example : evaluate 32 9 = true := by decide +kernel
example : evaluate 550 9 = true := by decide +kernel
example : evaluate 550 10 = false := by decide +kernel

example : Eventual 32 855 := (complete_initial (t:=9) (by decide) le_rfl (by decide) rfl).2
  (by unfold Progress.rule;omega)
example : Claim 89 2128 := Cross.Strip.Mesh.Beam.eight le_rfl rfl
example : Claim 550 14841 := Cross.Strip.Mesh.Beam.nine le_rfl rfl
example : Eventual 550 14841 := (tail_eventual (t:=9) le_rfl (by decide) rfl).2 le_rfl
example : ¬Eventual 550 16490 := by
  rw [tail_eventual (t:=10) le_rfl (by decide) rfl]
  decide

-- Malformed data and paths are rejected.
example : Cross.Strip.Mesh.Beam.check Cross.Strip.Mesh.Beam.small 0 0 = false := by decide +kernel
example : Cross.Strip.Mesh.Beam.sealedOK Cross.Strip.Mesh.Beam.large []
    Cross.Strip.Mesh.Beam.largePatch = false := by decide +kernel
example : Cross.Strip.Mesh.Beam.Barrier.checks 0 0
    Cross.Strip.Mesh.Beam.Barrier.route = false := by decide +kernel
example : Cross.Strip.Fixed.good 193 2589 1
    Cross.Strip.Fixed.path197 = false := by decide +kernel
example : Cross.Strip.Fixed.good 549 7228 6
    Cross.Strip.Fixed.path549.tail = false := by decide +kernel

/-- The nonmonotone exceptions in disjoint form. -/
example (r t : ℕ) (hr : 2 ≤ r) : Progress.rule r t ↔
    r=2 ∨ (r=3 ∧ t≤21) ∨ (r=4 ∧ t≤16) ∨
    ((r=5 ∨ r=6) ∧ t≤14) ∨ (r=7 ∧ t≤13) ∨
    ((r=8 ∨ r=9 ∨ r=12) ∧ t≤11) ∨
    ((r=10 ∨ r=11 ∨ r=13 ∨ r=14 ∨ r=15) ∧ (t≤9 ∨ t=11)) ∨
    (16≤r ∧ t≤9) := by
  unfold Progress.rule
  omega

-- The first eight differences from two regenerated tapes, testing the unpacking.
-- These small samples do not certify a whole block.
example : Cross.Strip.Fixed.Tape.raw ⟨9,575645757930928607785754125235293053298927604394698918744⟩
    193 1 8 = 1351 := by decide +kernel
example : Cross.Strip.Fixed.Tape.raw ⟨11,2433067773297133745527758860410256117777847650448251358174⟩
    543 1 8 = 3800 := by decide +kernel
