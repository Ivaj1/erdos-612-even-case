import OddAnchor
import Odd.AnchorDemo
open E612.Odd

#print axioms Cross.Strip.End.margin
#print axioms Cross.Strip.End.corner
#print axioms Cross.Strip.End.side
#print axioms Cross.Strip.End.shared
#print axioms Cross.Strip.End.payment
#print axioms Cross.Strip.allowance_flip
#print axioms Cross.Strip.Anchor.transfer
#print axioms Cross.Strip.Anchor.cycle
#print axioms Cross.Strip.Anchor.claim
#print axioms Cross.Strip.Mesh.Beam.Anchor.size
#print axioms Cross.Strip.Mesh.Beam.Anchor.result
#print axioms Cross.Strip.Mesh.Beam.Anchor.ridgeTests
#print axioms Cross.Strip.Mesh.Beam.Anchor.ridgeBoundary
#print axioms Cross.Strip.Mesh.Beam.Anchor.limits
#print axioms Cross.Strip.Mesh.Beam.Anchor.high9
#print axioms Table.Box.Checked.bounds
#print axioms Table.Box.coords
#print axioms Table.Box.reserve
#print axioms Table.Box.move
#print axioms Table.Box.graph
#print axioms Table.Flex.checked33_8
#print axioms Table.Flex.checked33_9
#print axioms Table.Flex.checked34_8
#print axioms Table.Flex.checked34_9
#print axioms Table.Flex.checked35_8
#print axioms Table.Flex.checked35_9
#print axioms Table.Flex.checked36_8
#print axioms Table.Box.checked36_9
#print axioms Table.Flex.checked37_8
#print axioms Table.Box.checked37_9
#print axioms Table.Flex.checked38_8
#print axioms Table.Flex.checked39_8
#print axioms Table.Flex.checked40_8
#print axioms Table.Box.checked41_8
#print axioms Anchor.low8
#print axioms Anchor.low9
#print axioms Anchor.remaining_iff
#print axioms Anchor.before
#print axioms Anchor.explicit_iff
#print axioms Anchor.kernel_iff
#print axioms Anchor.kernel_answer
#print axioms Anchor.block_count
#print axioms Anchor.individual_count
#print axioms Anchor.total_count
#print axioms Anchor.kernel_count
#print axioms Anchor.pending_iff
#print axioms Anchor.original
#print axioms Anchor.asymptotic
#print axioms Anchor.complete_tail
#print axioms Anchor.tail_eventual
#print axioms Anchor.complete_initial
#print axioms Anchor.other_columns
#print axioms Anchor.through_seven
#print axioms Anchor.exact_remainder
#print axioms Anchor.finite_reduction
#print axioms Anchor.conditional
#print axioms Anchor.conditional_eventual
#print axioms Anchor.block_inventory
#print axioms Anchor.reduced_pending
#print axioms Anchor.algorithm
#print axioms Anchor.admissible
#print axioms Anchor.finite_test

#print axioms Cross.Strip.Fixed.Scan.conv
#print axioms Cross.Strip.Fixed.Scan.Stream.bound
#print axioms Cross.Strip.Fixed.Scan.Stream.hasFull
#print axioms Cross.Strip.Fixed.Scan.Stream.hasWord
#print axioms Cross.Strip.Fixed.Scan.sound
#print axioms Cross.Strip.Fixed.Scan.paid
#print axioms Cross.Strip.Fixed.Scan.covered_paid
#print axioms Cross.Strip.Fixed.Scan.automatic
#print axioms Cross.Strip.Fixed.Scan.claim
#print axioms Cross.Strip.Fixed.Scan.batch193
#print axioms Cross.Strip.Fixed.Scan.bounds193
#print axioms Cross.Strip.Fixed.Scan.batch471
#print axioms Cross.Strip.Fixed.Scan.bounds471

open E612.Odd.Anchor

example : lookup 33 8 = .kernel true := by decide +kernel
example : lookup 40 8 = .kernel true := by decide +kernel
example : lookup 41 8 = .kernel true := by decide +kernel
example : lookup 42 8 = .c11 := by decide +kernel
example : lookup 88 8 = .c11 := by decide +kernel
example : lookup 89 8 = .kernel true := by decide +kernel
example : lookup 35 9 = .kernel true := by decide +kernel
example : lookup 36 9 = .kernel true := by decide +kernel
example : lookup 37 9 = .kernel true := by decide +kernel
example : lookup 38 9 = .c11 := by decide +kernel
example : lookup 192 9 = .c11 := by decide +kernel
example : lookup 193 9 = .block := by decide +kernel
example : lookup 471 9 = .block := by decide +kernel
example : lookup 474 9 = .block := by decide +kernel
example : lookup 475 9 = .kernel true := by decide +kernel
example : lookup 476 9 = .kernel true := by decide +kernel
example : lookup 549 9 = .kernel true := by decide +kernel
example : lookup 550 9 = .kernel true := by decide +kernel
example : evaluate 475 10 = false := by decide +kernel
example : evaluate 10 10 = false := by decide +kernel
example : evaluate 10 11 = true := by decide +kernel
example : evaluate 11 10 = false := by decide +kernel
example : evaluate 11 11 = true := by decide +kernel
example : evaluate 12 10 = true := by decide +kernel
example : Claim 41 976 := low8 (by decide) le_rfl
example : Claim 37 990 := low9 (by decide) le_rfl
example : Eventual 37 990 := (complete_initial (t:=9) (by decide) le_rfl (by decide) rfl).2
  (by unfold Progress.rule;omega)
example : Claim 475 12816 := Cross.Strip.Mesh.Beam.Anchor.high9 le_rfl rfl
example : Eventual 475 12816 := (tail_eventual (t:=9) le_rfl (by decide) rfl).2 le_rfl
example : ¬Eventual 475 14240 := by
  rw [tail_eventual (t:=10) le_rfl (by decide) rfl]
  decide

example : Cross.Strip.Mesh.Beam.check Cross.Strip.Mesh.Beam.Anchor.ridge 0 0 = false :=
  by decide +kernel
example : Cross.Strip.Mesh.Beam.sealedOK Cross.Strip.Mesh.Beam.Anchor.ridge []
    Cross.Strip.Mesh.Beam.Anchor.ridgePatch = false := by decide +kernel

/-- The nonmonotone exceptions in disjoint form. -/
example (r t : ℕ) (hr : 2 ≤ r) : Progress.rule r t ↔
    r=2 ∨ (r=3 ∧ t≤21) ∨ (r=4 ∧ t≤16) ∨
    ((r=5 ∨ r=6) ∧ t≤14) ∨ (r=7 ∧ t≤13) ∨
    ((r=8 ∨ r=9 ∨ r=12) ∧ t≤11) ∨
    ((r=10 ∨ r=11 ∨ r=13 ∨ r=14 ∨ r=15) ∧ (t≤9 ∨ t=11)) ∨
    (16≤r ∧ t≤9) := by
  unfold Progress.rule
  omega

section
open Cross.Strip.Fixed.Scan
example : check src471 dst471 513 471 7 14 7 = false := by decide +kernel
example : check src193 { dst193 with start := 2097152 } 397 193 7 14 7 = false := by decide +kernel
example : check { src471 with start := 0 } dst471 512 471 7 14 7 = false := by decide +kernel
example : check ⟨0,0⟩ ⟨0,4096⟩ 1 193 9 9 9 = false := by decide +kernel
example : check ⟨0,0⟩ ⟨0,1⟩ 1 193 9 9 9 = false := by decide +kernel
example : check ⟨0,0⟩ ⟨0,0⟩ 512 193 9 9 9 = true := by decide +kernel
end
