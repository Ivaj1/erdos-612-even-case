import OddSlab
import Odd.SlabLeaders
open E612.Odd

#print axioms Cross.Strip.Slab.leader_exists
#print axioms Cross.Strip.Slab.Leader.peak
#print axioms Cross.Strip.Slab.minimal_iff
#print axioms Cross.Strip.Slab.tight_iff
#print axioms Cross.Strip.Slab.nonfront
#print axioms Cross.Strip.Slab.funded
#print axioms Cross.Strip.Slab.leaders_iff
#print axioms Cross.Strip.Slab.Leader.excludes
#print axioms Cross.Strip.Slab.Leader.unique
#print axioms Cross.Strip.Slab.cover_iff
#print axioms Slab.leader_reduction
#print axioms Slab.covered_formula
#print axioms Cross.Strip.Slab.peak_exists
#print axioms Cross.Strip.Slab.slot_paid
#print axioms Cross.Strip.Slab.peaks_iff
#print axioms Slab.scheduled
#print axioms Slab.peak_formula
#print axioms Cross.Strip.Slab.live
#print axioms Cross.Strip.Slab.sum_den
#print axioms Cross.Strip.Slab.first_ok
#print axioms Cross.Strip.Slab.last_ok
#print axioms Cross.Strip.Slab.lower
#print axioms Cross.Strip.Slab.upper
#print axioms Cross.Strip.Slab.narrow
#print axioms Cross.Strip.Slab.checked
#print axioms Cross.Strip.Slab.Board.loc
#print axioms Cross.Strip.Slab.Board.slice
#print axioms Cross.Strip.Slab.Board.readVal
#print axioms Cross.Strip.Slab.Board.readXY
#print axioms Cross.Strip.Slab.Board.flagAt
#print axioms Cross.Strip.Slab.Board.size
#print axioms Cross.Strip.Slab.Board.smooth
#print axioms Cross.Strip.Slab.Board.guard
#print axioms Cross.Strip.Slab.Board.compareAt
#print axioms Cross.Strip.Slab.Board.refund
#print axioms Cross.Strip.Slab.transfer
#print axioms Cross.Strip.Slab.certify
#print axioms Cross.Strip.Slab.append
#print axioms Cross.Strip.Slab.covered
#print axioms Cross.Strip.Slab.block
#print axioms Cross.Strip.Slab.axes193
#print axioms Cross.Strip.Slab.valid193
#print axioms Cross.Strip.Slab.walls193
#print axioms Cross.Strip.Slab.grad193
#print axioms Cross.Strip.Slab.complete193
#print axioms Cross.Strip.Slab.block193
#print axioms Cross.Strip.Slab.solved
#print axioms Cross.Short.End.extra
#print axioms Cross.Short.Improved.transfer
#print axioms Cross.Short.Improved.cycle
#print axioms Cross.Short.Improved.claim
#print axioms Cross.Strip.Mesh.Beam.Improved.result8
#print axioms Cross.Strip.End.unit_end
#print axioms Cross.Strip.End.joint
#print axioms Cross.Strip.End.closing
#print axioms Cross.Strip.End.funded
#print axioms Cross.Strip.Tooth.transfer
#print axioms Cross.Strip.Tooth.cycle
#print axioms Cross.Strip.Tooth.claim
#print axioms Cross.Strip.Mesh.Beam.Tooth.size
#print axioms Cross.Strip.Mesh.Beam.Tooth.result
#print axioms Cross.Strip.Mesh.Beam.Tooth.crestTests
#print axioms Cross.Strip.Mesh.Beam.Tooth.crestBoundary
#print axioms Cross.Strip.Mesh.Beam.Tooth.limits
#print axioms Cross.Strip.Mesh.Beam.Tooth.high9
#print axioms Cross.Strip.Mesh.Beam.Tooth.octagonTests
#print axioms Cross.Strip.Mesh.Beam.Tooth.octagonBoundary
#print axioms Cross.Strip.Mesh.Beam.Tooth.limits8
#print axioms Cross.Strip.Mesh.Beam.Tooth.high8
#print axioms Table.Broad.Checked.bounds
#print axioms Table.Broad.coords
#print axioms Table.Broad.reserve
#print axioms Table.Broad.move
#print axioms Table.Broad.graph
#print axioms Table.Broad.checked42_8
#print axioms Table.Broad.checked43_8
#print axioms Table.Broad.checked44_8
#print axioms Table.Broad.checked38_9
#print axioms Table.Broad.checked39_9
#print axioms Table.Broad.checked40_9
#print axioms Slab.low8
#print axioms Slab.low9
#print axioms Slab.remaining_iff
#print axioms Slab.before
#print axioms Slab.explicit_iff
#print axioms Slab.kernel_iff
#print axioms Slab.kernel_answer
#print axioms Slab.block_count
#print axioms Slab.individual_count
#print axioms Slab.total_count
#print axioms Slab.kernel_count
#print axioms Slab.pending_iff
#print axioms Slab.original
#print axioms Slab.asymptotic
#print axioms Slab.complete_tail
#print axioms Slab.tail_eventual
#print axioms Slab.complete_initial
#print axioms Slab.complete_middle
#print axioms Slab.other_columns
#print axioms Slab.through_seven
#print axioms Slab.exact_remainder
#print axioms Slab.finite_reduction
#print axioms Slab.conditional
#print axioms Slab.conditional_eventual
#print axioms Slab.block_inventory
#print axioms Slab.reduced_pending
#print axioms Slab.algorithm
#print axioms Slab.admissible
#print axioms Slab.finite_test

open E612.Odd.Slab

example : lookup 41 8 = .kernel true := by decide +kernel
example : lookup 42 8 = .kernel true := by decide +kernel
example : lookup 44 8 = .kernel true := by decide +kernel
example : lookup 45 8 = .c11 := by decide +kernel
example : lookup 85 8 = .c11 := by decide +kernel
example : lookup 86 8 = .kernel true := by decide +kernel
example : lookup 88 8 = .kernel true := by decide +kernel
example : lookup 89 8 = .kernel true := by decide +kernel
example : lookup 37 9 = .kernel true := by decide +kernel
example : lookup 38 9 = .kernel true := by decide +kernel
example : lookup 40 9 = .kernel true := by decide +kernel
example : lookup 41 9 = .c11 := by decide +kernel
example : lookup 192 9 = .c11 := by decide +kernel
example : lookup 193 9 = .kernel true := by decide +kernel
example : lookup 195 9 = .kernel true := by decide +kernel
example : lookup 196 9 = .block := by decide +kernel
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
example : Claim 86 2056 := Cross.Strip.Mesh.Beam.Tooth.high8 le_rfl rfl
example : Claim 44 1048 := low8 (by decide) le_rfl
example : Claim 40 1071 := low9 (by decide) le_rfl
example : Eventual 40 1071 := (complete_initial (t:=9) (by decide) le_rfl (by decide) rfl).2
  (by unfold Progress.rule;omega)
example : Claim 193 5202 := Cross.Strip.Slab.solved le_rfl (by decide) rfl
example : Claim 195 5256 := Cross.Strip.Slab.solved (by decide) le_rfl rfl
example : Claim 456 12303 := Cross.Strip.Mesh.Beam.Tooth.high9 le_rfl rfl
example : Eventual 456 12303 := (tail_eventual (t:=9) le_rfl (by decide) rfl).2 le_rfl
example : ¬Eventual 456 13670 := by
  rw [tail_eventual (t:=10) le_rfl (by decide) rfl]
  decide

example : Cross.Strip.Mesh.Beam.check Cross.Strip.Mesh.Beam.Tooth.crest 0 0 = false :=
  by decide +kernel
example : Cross.Strip.Mesh.Beam.sealedOK Cross.Strip.Mesh.Beam.Tooth.crest []
    Cross.Strip.Mesh.Beam.Tooth.crestPatch = false := by decide +kernel

section
open Cross.Strip.Slab
example : Board.axes ⟨0,0,0⟩ 1 = false := by decide +kernel
example : Board.valid ⟨0,0,0⟩ 1 = true := by decide +kernel
example : Board.valid ⟨1,1,0⟩ 1 = false := by decide +kernel
example : Board.valid ⟨1,1,8388608⟩ 1 = true := by decide +kernel
example : Board.limit 1 193 131072 0 255 = true := by decide +kernel
example : Board.limit 1 193 131073 0 255 = false := by decide +kernel
example : Board.limit 1 193 131071 0 255 = false := by decide +kernel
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

/- These are failures of specific loss tests on the frozen vertex data.
They do not determine the truth of the graph bound at lower ranks. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam.Tooth

example : (12-octagon.U)*scale 85 < 27/2 ∧ 27/2 ≤ (12-octagon.U)*scale 86 := by
  norm_num [Spec.U,octagon,scale,unit]

example : 61/3 ≤ (14-crest.U)*scale 455 ∧ (27/2-crest.W)*scale 455 < 13 ∧
    13 ≤ (27/2-crest.W)*scale 456 := by
  norm_num [Spec.U,Spec.W,crest,scale,unit]

end E612.Odd.Cross.Strip.Mesh.Beam.Tooth

-- A flat interior is discarded. A missing endpoint cannot be used.
example : ¬ Cross.Strip.Slab.Peak (fun x z => x≤2 ∧ z=0) (fun _ _ => 0) 1 0 := by
  intro h
  have k := h 0 0 2 0 (by decide) (by decide) rfl rfl (.inl (by decide))
  norm_num at k

example : Cross.Strip.Slab.Peak (fun x z => x≤2 ∧ z=0) (fun _ _ => 0) 2 0 := by
  intro i j k l _ h _ _ e
  change k ≤ 2 ∧ l = 0 at h
  omega

-- In a tie the larger x wins, followed by the larger z.
example : Cross.Strip.Slab.Beats (fun _ _ => 5) 1 2 2 1 :=
  Or.inr ⟨rfl,Or.inl (by decide)⟩
example : ¬ Cross.Strip.Slab.Beats (fun _ _ => 5) 1 2 1 1 := by
  unfold Cross.Strip.Slab.Beats
  norm_num
