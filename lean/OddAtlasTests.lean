import OddAtlas
open E612.Odd

#print axioms Cross.Strip.Mesh.eightFinite
#print axioms Cross.Strip.Mesh.nineFinite
#print axioms Cross.Strip.Mesh.middleFinite
#print axioms Cross.Strip.Mesh.eightBoundary
#print axioms Cross.Strip.Mesh.nineBoundary
#print axioms Cross.Strip.Mesh.middleBoundary
#print axioms Cross.Strip.Mesh.tree_sound
#print axioms Cross.Strip.Mesh.rows_sound
#print axioms Cross.Strip.Mesh.full_test
#print axioms Cross.Strip.Mesh.feasible
#print axioms Cross.Strip.Mesh.finite_tilt
#print axioms Cross.Strip.Mesh.ordering_perm
#print axioms Cross.Strip.Mesh.cancellation
#print axioms Cross.Strip.Mesh.count_one
#print axioms Cross.Strip.Mesh.Chain.equal
#print axioms Cross.Strip.Mesh.Chain.cover
#print axioms Cross.Strip.Mesh.Chain.value
#print axioms Cross.Strip.Mesh.certified_sheet
#print axioms Cross.Strip.Mesh.subdivide
#print axioms Cross.Strip.Mesh.Sheet.walk
#print axioms Cross.Strip.Mesh.eightSurface
#print axioms Cross.Strip.Mesh.nineSurface
#print axioms Cross.Strip.Mesh.middleSurface
#print axioms Cross.Strip.Mesh.sixFinite
#print axioms Cross.Strip.Mesh.sixBoundary
#print axioms Cross.Strip.Mesh.sevenFinite
#print axioms Cross.Strip.Mesh.sevenBoundary
#print axioms Cross.Strip.Mesh.octFinite
#print axioms Cross.Strip.Mesh.octBoundary
#print axioms Cross.Strip.Mesh.tiny_sheet
#print axioms Cross.Strip.Mesh.tiny_tilt
#print axioms Cross.Short.End.bound
#print axioms Cross.Short.End.widePay
#print axioms Cross.Short.End.equalPay
#print axioms Cross.Short.End.pay
#print axioms Cross.Short.transfer
#print axioms Cross.Short.cycle
#print axioms Cross.Short.claim
#print axioms Cross.Short.Path.inside
#print axioms Cross.Short.Path.move_at
#print axioms Cross.Short.Path.along
#print axioms Cross.Short.size
#print axioms Cross.Short.result
#print axioms Cross.Short.six_claim
#print axioms Cross.Short.seven_claim
#print axioms Cross.Short.eight_claim
#print axioms Table.Credit.checked24_7
#print axioms Table.Credit.checked25_7
#print axioms Table.Credit.checked26_7
#print axioms Table.Credit.checked27_7
#print axioms Table.Credit.checked28_7
#print axioms Table.Credit.checked29_7
#print axioms Table.Credit.checked30_7
#print axioms Table.Credit.checked31_7
#print axioms Table.Credit.checked32_7
#print axioms Table.Credit.checked33_7
#print axioms Table.Wide.Checked.bounds
#print axioms Table.Wide.legalFlag
#print axioms Table.Wide.small
#print axioms Table.Wide.graph
#print axioms Atlas.seven_gap
#print axioms Atlas.other_columns
#print axioms Atlas.through_seven
#print axioms Atlas.finite_reduction
#print axioms Cross.Strip.Mesh.Jump.rise
#print axioms Cross.Strip.Mesh.Jump.fall
#print axioms Cross.Strip.Mesh.Jump.first
#print axioms Cross.Strip.Mesh.Jump.second
#print axioms Cross.Strip.Mesh.Jump.legalWord
#print axioms Cross.Strip.Mesh.Jump.legalColours
#print axioms Cross.Strip.Mesh.Jump.surplus
#print axioms Cross.Strip.Mesh.Jump.incompatible
#print axioms Cross.Strip.Mesh.Jump.obstruction
#print axioms Atlas.eight
#print axioms Atlas.upper
#print axioms Atlas.nine
#print axioms Atlas.explicit_iff
#print axioms Atlas.complete_tail
#print axioms Atlas.tail_eventual
#print axioms Atlas.remaining_iff
#print axioms Atlas.small_iff
#print axioms Atlas.block_iff
#print axioms Atlas.kernel_iff
#print axioms Atlas.kernel_answer
#print axioms Atlas.block_count
#print axioms Atlas.individual_count
#print axioms Atlas.total_count
#print axioms Atlas.kernel_count
#print axioms Atlas.original
#print axioms Atlas.asymptotic
#print axioms Atlas.pending_iff
#print axioms Atlas.conditional
#print axioms Atlas.conditional_eventual
#print axioms Progress.necessary_rule
#print axioms Cross.Strip.Block.claim
#print axioms Rim.external_answer

open Atlas
example : lookup 10 10 = .kernel false := by decide +kernel
example : lookup 11 10 = .kernel false := by decide +kernel
example : lookup 12 10 = .kernel true := by decide +kernel
example : lookup 11 11 = .kernel true := by decide +kernel
example : lookup 2 999 = .kernel true := by decide +kernel
example : lookup 9 10 = .kernel true := by decide +kernel
example : lookup 32 6 = .kernel true := by decide +kernel
example : lookup 23 7 = .kernel true := by decide +kernel
example : lookup 24 7 = .kernel true := by decide +kernel
example : lookup 278 7 = .kernel true := by decide +kernel
example : lookup 33 7 = .kernel true := by decide +kernel
example : lookup 34 7 = .kernel true := by decide +kernel
example : lookup 23 8 = .kernel true := by decide +kernel
example : lookup 24 8 = .c11 := by decide +kernel
example : lookup 114 8 = .c11 := by decide +kernel
example : lookup 115 8 = .kernel true := by decide +kernel
example : lookup 23 9 = .kernel true := by decide +kernel
example : lookup 24 9 = .c11 := by decide +kernel
example : lookup 192 8 = .kernel true := by decide +kernel
example : lookup 193 8 = .kernel true := by decide +kernel
example : lookup 11432 8 = .kernel true := by decide +kernel
example : lookup 11433 8 = .kernel true := by decide +kernel
example : lookup 192 9 = .c11 := by decide +kernel
example : lookup 193 9 = .block := by decide +kernel
example : lookup 1599 9 = .block := by decide +kernel
example : lookup 1600 9 = .kernel true := by decide +kernel
example : lookup 2999 9 = .kernel true := by decide +kernel
example : lookup 3000 9 = .kernel true := by decide +kernel
example : lookup 99980 9 = .kernel true := by decide +kernel
example : lookup 99981 9 = .kernel true := by decide +kernel
example : lookup 31 6 = .kernel true := by decide +kernel
example : lookup 80 6 = .kernel true := by decide +kernel
example : lookup 81 6 = .kernel true := by decide +kernel
example : lookup 279 7 = .kernel true := by decide +kernel
example : lookup 13 10 = .kernel false := by decide +kernel
example : lookup 14 10 = .kernel false := by decide +kernel
example : lookup 15 10 = .kernel false := by decide +kernel
example : lookup 15 11 = .kernel true := by decide +kernel
example : lookup 16 11 = .kernel false := by decide +kernel
example : lookup 1600 10 = .kernel false := by decide +kernel
example : Claim 193 (8*(3*193-1)) := Atlas.eight (by decide) rfl
example : Claim 1600 (9*(3*1600-1)) := Atlas.nine (by decide) rfl
example : Claim 3000 (9*(3*3000-1)) := Atlas.upper (by decide) rfl
example : Claim 32 570 := Cross.Short.six_claim (by decide) rfl
example : Claim 34 707 := Cross.Short.seven_claim (by decide) rfl
example : Claim 115 2752 := Cross.Short.eight_claim (by decide) rfl
example : Eventual 24 497 := through_seven (t:=7) (by decide) (by decide) (by decide) rfl
example : Eventual 33 686 := through_seven (t:=7) (by decide) (by decide) (by decide) rfl
example : Table.Four.shape Table.Credit.c33_7 = false := by decide +kernel
example : Table.Wide.shape Table.Credit.c33_7 = true := by decide +kernel
open Cross.Strip.Mesh
example : compact six 0 0=false := by decide +kernel
example : miniAudit six [] sixPatch=false := by decide +kernel
example : checked middle middleData.head! 0=false := by decide +kernel
example : closed [eightData.head!] []=false := by decide +kernel
example : audit eight [eightData.head!] eightPatch=false := by decide +kernel
example : wall (1,1)=false := by decide +kernel
example : top (0,0)=false := by decide +kernel

-- Disjoint rows of the published formula, independent of certificate data.
example (r t : ℕ) (hr : 2 ≤ r) : Progress.rule r t ↔
    r=2 ∨ (r=3 ∧ t≤21) ∨ (r=4 ∧ t≤16) ∨
    ((r=5 ∨ r=6) ∧ t≤14) ∨ (r=7 ∧ t≤13) ∨
    ((r=8 ∨ r=9 ∨ r=12) ∧ t≤11) ∨
    ((r=10 ∨ r=11 ∨ r=13 ∨ r=14 ∨ r=15) ∧ (t≤9 ∨ t=11)) ∨
    (16≤r ∧ t≤9) := by
  unfold Progress.rule
  omega
