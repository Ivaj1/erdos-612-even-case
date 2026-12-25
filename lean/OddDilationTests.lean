import OddDilation

namespace E612.Odd
#print Claim
#print Eventual
#print Progress.rule
#print Dilation.waiting
#print Dilation.stop
#print Window.Possible
#print Window.Criterion
#check Table.Dilate.via_table
#check Window.graph
#check Offset.Local
#check Offset.graph
#check Offset.triangle_eq
#check Offset.reduced_graph
#check Offset.necessary
#check Offset.no_fixed_tail
#check Window.impossible
#check Window.Fixed.not_projected
#check Table.Drift.blocked
#check Dilation.original
#check Dilation.explicit_original
#check Dilation.explicit_eventual
#check Dilation.sharp
#check Dilation.through_eighteen
#check Dilation.through_five
#check Dilation.five_original
#check Dilation.remaining_iff
#check Dilation.pending_count
#check Dilation.solved_count

#print axioms Table.Dilate.project_pair
#print axioms Table.Dilate.triple
#print axioms Table.Dilate.transition
#print axioms Table.Dilate.via_table
#print axioms Table.Dilate.block
#print axioms Table.Drift.exact_error
#print axioms Table.Drift.span
#print axioms Table.Drift.blocked
#print axioms Window.sum_error
#print axioms Offset.cancel
#print axioms Offset.motion
#print axioms Offset.step
#print axioms Offset.graph
#print axioms Offset.separated
#print axioms Offset.three_sum
#print axioms Offset.triangle_eq
#print axioms Offset.local_reduced
#print axioms Offset.reduced_graph
#print axioms Offset.slice
#print axioms Offset.necessary
#print axioms Offset.no_fixed_tail
#print axioms Window.genuine
#print axioms Window.graph
#print axioms Window.confined
#print axioms Window.alternating
#print axioms Window.barrier
#print axioms Window.impossible
#print axioms Window.Fixed.balance
#print axioms Window.Fixed.possible
#print axioms Window.Fixed.blocked
#print axioms Window.Fixed.two
#print axioms Window.Fixed.not_projected
#print axioms Mesh.Return.border_pay
#print axioms Mesh.Return.entry_pay
#print axioms Mesh.Return.along
#print axioms Mesh.Return.step
#print axioms Mesh.Return.sufficient
#print axioms ReturnT5.from18
#print axioms ReturnT5.tailRule
#print axioms ReturnT6.tailRule
#print axioms ReturnT7.tailRule
#print axioms rank18_6
#print axioms rank18_7
#print axioms rank18_8
#print axioms rank18_9
#print axioms Dilation.through_five
#print axioms Dilation.five_original
#print axioms Dilation.through_eighteen
#print axioms Dilation.explicit_original
#print axioms Dilation.explicit_eventual
#print axioms Dilation.explicit_iff
#print axioms Dilation.sharp
#print axioms Dilation.original
#print axioms Dilation.verdict_none
#print axioms Dilation.verdict_some
#print axioms Dilation.residual
#print axioms Dilation.large_iff
#print axioms Dilation.remaining_iff
#print axioms Dilation.gain
#print axioms Dilation.pending_count
#print axioms Dilation.solved_count

example : Dilation.verdict 2 10000 = some true := by decide +kernel
example : Dilation.verdict 10 10 = some false := by decide +kernel
example : Dilation.verdict 10 11 = some true := by decide +kernel
example : Dilation.verdict 11 10 = some false := by decide +kernel
example : Dilation.verdict 11 11 = some true := by decide +kernel
example : Dilation.verdict 12 11 = some true := by decide +kernel
example : Dilation.verdict 17 9 = some true := by decide +kernel
example : Dilation.pending 18 = [] := by decide +kernel
example : Dilation.verdict 18 9 = some true := by decide +kernel
example : Dilation.verdict 18 10 = some false := by decide +kernel
example : Dilation.pending 19 = [6,7,8,9] := by decide +kernel
example : Dilation.verdict 19 5 = some true := by decide +kernel
example : Dilation.verdict 20 5 = some true := by decide +kernel
example : Dilation.verdict 21 5 = some true := by decide +kernel
example : Dilation.verdict 39 5 = some true := by decide +kernel
example : Dilation.verdict 40 5 = some true := by decide +kernel
example : Dilation.pending 80 = [6,7,8,9] := by decide +kernel
example : Dilation.pending 81 = [7,8,9] := by decide +kernel
example : Dilation.pending 278 = [7,8,9] := by decide +kernel
example : Dilation.pending 279 = [8,9] := by decide +kernel
example : Dilation.pending 462871 = [8,9] := by decide +kernel
example : Dilation.pending 462872 = [9] := by decide +kernel
example : Dilation.pending 6443718 = [9] := by decide +kernel
example : Dilation.pending 6443719 = [] := by decide +kernel
example : Dilation.verdict 6443719 10 = some false := by decide +kernel
example : Claim 18 477 := rank18_9
example : Claim 39 580 := Table.Dilate.block (by decide) (by decide)
example : Claim 40 595 := ReturnT5.tailRule (by decide)
example : Claim 81 1452 := ReturnT6.tailRule (by decide)
example : Claim 279 5852 := ReturnT7.tailRule (by decide)
end E612.Odd
