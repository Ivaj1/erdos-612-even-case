import OddReduced

namespace E612.Odd
open Reduced

#print Claim
#print Eventual
#print Reduced.low
#print Strip.hole
#print Reduced.waiting
#check @Reduced.classified
#check @Reduced.large_iff
#check @Reduced.large_degree
#check @Reduced.large_asymptotic
#check @Reduced.resolve_original
#check @Reduced.resolve_sharp
#check @Reduced.pending_count

#print axioms Bottleneck.eight
#print axioms Bottleneck.nine
#print axioms Pulse.eight
#print axioms Pulse.nine
#print axioms Pulse.move
#print axioms Pulse.step
#print axioms Pulse.verified
#print axioms Stroke.endpoint
#print axioms Stroke.constant_tail
#print axioms Ramp.sound
#print axioms Ramp.full
#print axioms PathCode.sound
#print axioms PathCode.full
#print axioms Short.full
#print axioms Strip.allColumns
#print axioms Strip.marked_false
#print axioms Strip.outside
#print axioms Strip.rank_false_from_53
#print axioms Strip.high_false_from_fourteen
#print axioms Reduced.first_eight
#print axioms Reduced.first_nine
#print axioms Reduced.large_iff
#print axioms Reduced.large_except_nine
#print axioms Reduced.large_degree
#print axioms Reduced.large_asymptotic
#print axioms Reduced.classified
#print axioms Reduced.mem_pending
#print axioms Reduced.finite_pending
#print axioms Reduced.waiting_bounds
#print axioms Reduced.verdict_none
#print axioms Reduced.verdict_some
#print axioms Reduced.uses_search
#print axioms Reduced.resolve_iff
#print axioms Reduced.same
#print axioms Reduced.resolve_original
#print axioms Reduced.resolve_eventual
#print axioms Reduced.resolve_sharp
#print axioms Reduced.explicit_sharp
#print axioms Reduced.mem_ranks
#print axioms Reduced.mem_entries
#print axioms Reduced.entries_count
#print axioms Reduced.pending_count
#print axioms Replace.exact_iff
#print axioms odd_iff

example : verdict 2 50000 = some true := by decide +kernel
example : verdict 3 21 = some true := by decide +kernel
example : verdict 3 22 = some false := by decide +kernel
example : verdict 10 10 = some false := by decide +kernel
example : verdict 10 11 = some true := by decide +kernel
example : verdict 11 10 = some false := by decide +kernel
example : verdict 11 11 = some true := by decide +kernel
example : verdict 12 10 = some true := by decide +kernel
example : verdict 13 9 = some true := by decide +kernel
example : verdict 13 14 = some false := by decide +kernel
example : verdict 13 419 = some false := by decide +kernel
example : verdict 16 4 = none := by decide +kernel
example : verdict 15 9 = some true := by decide +kernel
example : verdict 16 9 = none := by decide +kernel
example : verdict 17 13 = none := by decide +kernel
example : verdict 18 13 = some false := by decide +kernel
example : verdict 21 12 = none := by decide +kernel
example : verdict 22 12 = some false := by decide +kernel
example : verdict 23 12 = none := by decide +kernel
example : verdict 24 12 = some false := by decide +kernel
example : verdict 31 11 = none := by decide +kernel
example : verdict 32 11 = some false := by decide +kernel
example : verdict 34 11 = some false := by decide +kernel
example : verdict 35 11 = none := by decide +kernel
example : verdict 38 11 = none := by decide +kernel
example : verdict 39 11 = some false := by decide +kernel
example : verdict 50 10 = none := by decide +kernel
example : verdict 51 10 = some false := by decide +kernel
example : verdict 52 10 = none := by decide +kernel
example : verdict 53 10 = some false := by decide +kernel
example : verdict 63 4 = none := by decide +kernel
example : verdict 64 4 = some true := by decide +kernel
example : verdict 379 6 = none := by decide +kernel
example : verdict 380 6 = some true := by decide +kernel
example : verdict 506 5 = none := by decide +kernel
example : verdict 507 5 = some true := by decide +kernel
example : verdict 3261 7 = none := by decide +kernel
example : verdict 3262 7 = some true := by decide +kernel
example : verdict 1799401 8 = none := by decide +kernel
example : verdict 1799402 8 = some true := by decide +kernel
example : verdict 37475204 9 = none := by decide +kernel
example : verdict 37475205 9 = some true := by decide +kernel
example : verdict 37475205 10 = some false := by decide +kernel
example : Reduced.pending 13 = [10,11,12,13] := by decide +kernel
example : Reduced.pending 380 = [5,7,8,9] := by decide +kernel
example : Reduced.pending 3262 = [8,9] := by decide +kernel
example : Reduced.pending 1799402 = [9] := by decide +kernel
example : Reduced.pending 37475205 = [] := by decide +kernel

end E612.Odd
