import OddProgress

namespace E612.Odd
open Progress

#print Claim
#print Eventual
#print Progress.stop
#print Progress.rule
#check @Progress.necessary_rule
#check @Progress.remaining_iff
#check @Progress.explicit_original
#check @Progress.explicit_eventual
#print Progress.waiting
#print Palette.Legal
#print Palette.Pass
#check @Palette.degree_iff
#check @Palette.evaluate_iff
#check @Progress.upper
#check @Progress.classified
#check @Progress.large_degree
#check @Progress.large_asymptotic
#check @Progress.resolve_original
#check @Progress.resolve_eventual
#check @Progress.resolve_sharp
#check @Progress.pending_count

#print axioms Palette.pivot
#print axioms Palette.share
#print axioms Palette.coded
#print axioms Palette.legal
#print axioms Palette.bfs_legal
#print axioms Palette.count
#print axioms Palette.total
#print axioms Palette.spine
#print axioms Palette.min_eq
#print axioms Palette.word_bound
#print axioms Palette.potential
#print axioms Palette.exact_iff
#print axioms Palette.degree_iff
#print axioms Palette.check_iff
#print axioms Palette.decide_iff
#print axioms Palette.evaluate_iff
#print axioms Palette.vertices
#print axioms Joint.move
#print axioms Joint.reserve_sum
#print axioms Joint.verified
#print axioms Joint.safe8
#print axioms Joint.safe9
#print axioms Joint.eight
#print axioms Joint.nine
#print axioms Joint.Limits.reach8
#print axioms Joint.Limits.reach9
#print axioms Joint.Limits.rank8
#print axioms Joint.Limits.rank9
#print axioms Progress.upper
#print axioms Progress.initial
#print axioms Progress.explicit_iff
#print axioms Progress.necessary_rule
#print axioms Progress.remaining_iff
#print axioms Progress.explicit_original
#print axioms Progress.explicit_eventual
#print axioms Progress.upper_negative
#print axioms Progress.split_at_eleven
#print axioms Progress.sixteen
#print axioms Progress.four
#print axioms Progress.first_seven
#print axioms Progress.first_eight
#print axioms Progress.first_nine
#print axioms Progress.large_iff
#print axioms Progress.large_except_nine
#print axioms Progress.large_degree
#print axioms Progress.large_asymptotic
#print axioms Progress.classified
#print axioms Progress.mem_pending
#print axioms Progress.finite_pending
#print axioms Progress.verdict_none
#print axioms Progress.verdict_some
#print axioms Progress.uses_search
#print axioms Progress.resolve_iff
#print axioms Progress.same
#print axioms Progress.resolve_original
#print axioms Progress.resolve_eventual
#print axioms Progress.resolve_sharp
#print axioms Progress.explicit_sharp
#print axioms Progress.mem_ranks
#print axioms Progress.mem_entries
#print axioms Progress.entries_count
#print axioms Progress.pending_count
#print axioms Progress.before
#print axioms Progress.solved_count
#print axioms Progress.up_to_four
#print axioms Progress.sixteen_iff
#print axioms HalfT4.tail
#print axioms HalfT5.tail
#print axioms HalfT6.tail
#print axioms Mesh.Half.along
#print axioms HalfT6.wide
#print axioms HalfT6.longer
#print axioms HalfT6.reduced
#print axioms HalfT7.tail
#print axioms Mesh.Half.reuse_sound
#print axioms Mesh.Half.on_border
#print axioms HalfT5.reduced
#print axioms HalfT7.reduced
#print axioms odd_iff

example : verdict 2 50000 = some true := by decide +kernel
example : verdict 3 21 = some true := by decide +kernel
example : verdict 3 22 = some false := by decide +kernel
example : verdict 10 10 = some false := by decide +kernel
example : verdict 10 11 = some true := by decide +kernel
example : verdict 11 10 = some false := by decide +kernel
example : verdict 11 11 = some true := by decide +kernel
example : verdict 12 10 = some true := by decide +kernel
example : verdict 12 11 = some true := by decide +kernel
example : verdict 13 9 = some true := by decide +kernel
example : verdict 13 10 = some false := by decide +kernel
example : verdict 13 11 = some true := by decide +kernel
example : verdict 13 12 = some false := by decide +kernel
example : verdict 13 13 = some false := by decide +kernel
example : verdict 13 14 = some false := by decide +kernel
example : verdict 14 10 = some false := by decide +kernel
example : verdict 14 11 = some true := by decide +kernel
example : verdict 14 12 = some false := by decide +kernel
example : verdict 15 9 = some true := by decide +kernel
example : verdict 15 10 = some false := by decide +kernel
example : verdict 15 11 = some true := by decide +kernel
example : verdict 15 12 = some false := by decide +kernel
example : verdict 16 4 = some true := by decide +kernel
example : verdict 16 5 = some true := by decide +kernel
example : verdict 16 9 = some true := by decide +kernel
example : verdict 16 10 = some false := by decide +kernel
example : verdict 16 11 = some false := by decide +kernel
example : verdict 16 12 = some false := by decide +kernel
example : verdict 17 13 = some false := by decide +kernel
example : verdict 18 13 = some false := by decide +kernel
example : verdict 39 4 = some true := by decide +kernel
example : verdict 40 4 = some true := by decide +kernel
example : verdict 52 10 = some false := by decide +kernel
example : verdict 53 10 = some false := by decide +kernel
example : verdict 12633107 10 = some false := by decide +kernel
example : verdict 127 5 = none := by decide +kernel
example : verdict 128 5 = some true := by decide +kernel
example : verdict 139 6 = none := by decide +kernel
example : verdict 140 6 = some true := by decide +kernel
example : verdict 756 7 = none := by decide +kernel
example : verdict 757 7 = some true := by decide +kernel
example : verdict 948167 8 = none := by decide +kernel
example : verdict 948168 8 = some true := by decide +kernel
example : verdict 12633106 9 = none := by decide +kernel
example : verdict 12633107 9 = some true := by decide +kernel
example : Progress.pending 13 = [] := by decide +kernel
example : Progress.pending 15 = [] := by decide +kernel
example : Progress.pending 16 = [] := by decide +kernel
example : Progress.pending 17 = [5, 6, 7, 8, 9] := by decide +kernel
example : Progress.pending 127 = [5, 6, 7, 8, 9] := by decide +kernel
example : Progress.pending 128 = [6, 7, 8, 9] := by decide +kernel
example : Progress.pending 140 = [7, 8, 9] := by decide +kernel
example : Progress.pending 757 = [8, 9] := by decide +kernel
example : Progress.pending 948168 = [9] := by decide +kernel
example : Progress.pending 12633107 = [] := by decide +kernel

end E612.Odd
