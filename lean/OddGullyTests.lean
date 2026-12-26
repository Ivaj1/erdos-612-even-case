import OddGully
import Odd.GullyFinish
import Odd.GullyExample
import Odd.GullyRepeat
open E612.Odd

#print axioms Cross.Strip.Slab.Gully.position
#print axioms Cross.Strip.Slab.Gully.smallSpan
#print axioms Cross.Strip.Slab.Gully.coord
#print axioms Cross.Strip.Slab.Gully.localXY
#print axioms Cross.Strip.Slab.Gully.modDig
#print axioms Cross.Strip.Slab.Gully.appendLt
#print axioms Cross.Strip.Slab.Gully.leftDig
#print axioms Cross.Strip.Slab.Gully.rightDig
#print axioms Cross.Strip.Slab.Gully.Stream.readCell
#print axioms Cross.Strip.Slab.Gully.Stream.window
#print axioms Cross.Strip.Slab.Gully.Stream.readTag
#print axioms Cross.Strip.Slab.Gully.Stream.readPrice
#print axioms Cross.Strip.Slab.Gully.Stream.inside
#print axioms Cross.Strip.Slab.Gully.Stream.pageGood
#print axioms Cross.Strip.Slab.Gully.Stream.gridXY
#print axioms Cross.Strip.Slab.Gully.Stream.priceAt
#print axioms Cross.Strip.Slab.Gully.Stream.price
#print axioms Cross.Strip.Slab.Gully.Stream.flagAt
#print axioms Cross.Strip.Slab.Gully.certify
#print axioms Cross.Strip.Slab.Gully.append
#print axioms Cross.Strip.Slab.Gully.shallow_start
#print axioms Cross.Strip.Slab.Gully.shallow_stop
#print axioms Cross.Strip.Slab.Gully.deep_gap
#print axioms Cross.Strip.Slab.Gully.deep_start
#print axioms Cross.Strip.Slab.Gully.projected
#print axioms Cross.Strip.Slab.Gully.compareAt
#print axioms Cross.Strip.Slab.Gully.refund
#print axioms Cross.Strip.Slab.Gully.transfer
#print axioms Cross.Strip.Slab.Gully.Stream.size
#print axioms Cross.Strip.Slab.Gully.Stream.zeroAt
#print axioms Cross.Strip.Slab.Gully.Stream.gradient
#print axioms Cross.Strip.Slab.Gully.Stream.slopes
#print axioms Cross.Strip.Slab.Gully.Stream.smooth
#print axioms Cross.Strip.Slab.Gully.necessary
#print axioms Cross.Strip.Slab.Gully.covered
#print axioms Cross.Strip.Slab.Gully.pays
#print axioms Cross.Strip.Slab.Gully.block
#print axioms Cross.Strip.Slab.Gully.affine
#print axioms Cross.Strip.Slab.Gully.between
#print axioms Cross.Strip.Slab.Gully.Edges.mem
#print axioms Cross.Strip.Slab.Gully.endpoints
#print axioms Cross.Strip.Slab.Gully.Corners.bound
#print axioms Cross.Strip.Slab.Gully.Tilt.bound
#print axioms Cross.Strip.Slab.Gully.Covers.bound
#print axioms Cross.Strip.Slab.Gully.unitCover
#print axioms Cross.Strip.Slab.Gully.segmented_iff
#print axioms Cross.Strip.Slab.Gully.geometry196
#print axioms Cross.Strip.Slab.Gully.complete196
#print axioms Cross.Strip.Slab.Gully.block196
#print axioms Cross.Strip.Slab.Gully.solved
#print axioms Table.Broad.gather
#print axioms Table.Broad.joinRows
#print axioms Table.Broad.checked45_8
#print axioms Table.Broad.checked41_9
#print axioms Gully.remaining_iff
#print axioms Gully.before
#print axioms Gully.first8
#print axioms Gully.first9
#print axioms Gully.explicit_iff
#print axioms Gully.kernel_iff
#print axioms Gully.kernel_answer
#print axioms Gully.block_count
#print axioms Gully.individual_count
#print axioms Gully.total_count
#print axioms Gully.kernel_count
#print axioms Gully.pending_iff
#print axioms Gully.segmented_pending
#print axioms Gully.original
#print axioms Gully.asymptotic
#print axioms Gully.complete_tail
#print axioms Gully.tail_eventual
#print axioms Gully.complete_initial
#print axioms Gully.complete_middle
#print axioms Gully.other_columns
#print axioms Gully.through_seven
#print axioms Gully.exact_remainder
#print axioms Gully.finite_reduction
#print axioms Gully.conditional
#print axioms Gully.conditional_eventual
#print axioms Gully.block_inventory
#print axioms Gully.reduced_pending
#print axioms Gully.algorithm
#print axioms Gully.admissible
#print axioms Gully.finite_test
#print axioms Gully.formula_of_segments

#print axioms Cross.Strip.Slab.Gully.paid_iff
#print axioms Cross.Strip.Slab.Gully.unitWords
#print axioms Cross.Strip.Slab.Gully.coded_iff
#print axioms Cross.Strip.Slab.Gully.Coded.claim
#print axioms Cross.Strip.Slab.Gully.sampleBounds
#print axioms Cross.Strip.Slab.Gully.sampleWord
#print axioms Cross.Strip.Slab.Gully.sampleZeroFails
#print axioms Cross.Strip.Slab.Gully.samplePayment
#print axioms Cross.Strip.Slab.Gully.Trace.point
#print axioms Cross.Strip.Slab.Gully.Trace.step
#print axioms Cross.Strip.Slab.Gully.Trace.Valid.join
#print axioms Cross.Strip.Slab.Gully.Trace.Valid.reuse
#print axioms Cross.Strip.Slab.Gully.Trace.extrema
#print axioms Cross.Strip.Slab.Gully.Trace.tilt_iff
#print axioms Cross.Strip.Slab.Gully.Trace.pairValid
#print axioms Cross.Strip.Slab.Gully.Trace.shared
#print axioms Cross.Strip.Slab.Gully.Trace.sampleReuse
#print axioms Cross.Strip.Slab.Gully.Trace.sampleExtrema
#print axioms Cross.Strip.Slab.Gully.Trace.sampleViaTrace
#print axioms Gully.coded_pending
#print axioms Gully.formula_of_words

open E612.Odd.Gully

example : lookup 41 8 = .kernel true := by decide +kernel
example : lookup 42 8 = .kernel true := by decide +kernel
example : lookup 44 8 = .kernel true := by decide +kernel
example : lookup 45 8 = .kernel true := by decide +kernel
example : lookup 46 8 = .c11 := by decide +kernel
example : lookup 85 8 = .c11 := by decide +kernel
example : lookup 86 8 = .kernel true := by decide +kernel
example : lookup 88 8 = .kernel true := by decide +kernel
example : lookup 89 8 = .kernel true := by decide +kernel
example : lookup 37 9 = .kernel true := by decide +kernel
example : lookup 38 9 = .kernel true := by decide +kernel
example : lookup 40 9 = .kernel true := by decide +kernel
example : lookup 41 9 = .kernel true := by decide +kernel
example : lookup 42 9 = .c11 := by decide +kernel
example : lookup 192 9 = .c11 := by decide +kernel
example : lookup 193 9 = .kernel true := by decide +kernel
example : lookup 195 9 = .kernel true := by decide +kernel
example : lookup 196 9 = .kernel true := by decide +kernel
example : lookup 198 9 = .kernel true := by decide +kernel
example : lookup 199 9 = .block := by decide +kernel
example : lookup 455 9 = .block := by decide +kernel
example : lookup 456 9 = .kernel true := by decide +kernel
example : lookup 474 9 = .kernel true := by decide +kernel
example : lookup 475 9 = .kernel true := by decide +kernel
example : evaluate 475 10 = false := by decide +kernel
example : evaluate 10 10 = false := by decide +kernel
example : evaluate 10 11 = true := by decide +kernel
example : evaluate 11 10 = false := by decide +kernel
example : evaluate 11 11 = true := by decide +kernel
example : evaluate 12 10 = true := by decide +kernel
example : Claim 45 1072 := first8
example : Claim 41 1098 := first9
example : Claim 196 5283 := Cross.Strip.Slab.Gully.solved le_rfl (by decide) rfl
example : Claim 197 5310 := Cross.Strip.Slab.Gully.solved (by decide) (by decide) rfl
example : Eventual 198 5337 := (complete_middle (t:=9) (by decide) le_rfl (by decide) rfl).2 le_rfl
example : ¬Eventual 198 5930 := by
  rw [complete_middle (t:=10) (by decide) le_rfl (by decide) rfl]
  decide

section
open Cross.Strip.Slab.Gully
example : decode 196 5 [17,0] = [(6,some (-84/196)),(7,some 0)] := by decide +kernel
example : Cross.Strip.Slab.Gully.slope 196 15 = 166/196 := by decide +kernel
example : Cross.Strip.Slab.Gully.slope 453 7 = -1/453 := by decide +kernel
example : start 196 198 2 14 14 = 2772 := by decide +kernel
example : collar 2 14 ∧ 14+1-2=13 := by decide +kernel
example : ¬ collar 1 14 := by decide +kernel
example : ¬ Covers (fun _ _ => 0) 1 1 1 1 0 6 3 [] := by rw [Covers];omega
example : ¬ Covers (fun _ _ => 0) 1 1 1 1 0 6 3 [(4,none)] := by
  rw [Covers.eq_def]
  simp [Covers]
example : ¬ Covers (fun _ _ => 0) 1 1 1 1 0 6 3 [(7,none)] := by
  rw [Covers.eq_def]
  simp
end

/-- The nonmonotone exceptions in disjoint form. -/
example (r t : ℕ) (hr : 2 ≤ r) : Progress.rule r t ↔
    r=2 ∨ (r=3 ∧ t≤21) ∨ (r=4 ∧ t≤16) ∨
    ((r=5 ∨ r=6) ∧ t≤14) ∨ (r=7 ∧ t≤13) ∨
    ((r=8 ∨ r=9 ∨ r=12) ∧ t≤11) ∨
    ((r=10 ∨ r=11 ∨ r=13 ∨ r=14 ∨ r=15) ∧ (t≤9 ∨ t=11)) ∨
    (16≤r ∧ t≤9) := by
  unfold Progress.rule
  omega
