import OddCredit

open E612.Odd

#print axioms Table.Credit.slopes
#print axioms Table.Credit.rim
#print axioms Table.Credit.small
#print axioms Table.Credit.large
#print axioms Table.Credit.move
#print axioms Table.Credit.graph
#print axioms Table.Credit.checked31_6
#print axioms Table.Credit.case_31_6
#print axioms Table.Credit.checked23_7
#print axioms Table.Credit.case_23_7
#print axioms Table.Credit.checked19_8
#print axioms Table.Credit.case_19_8
#print axioms Table.Credit.checked20_8
#print axioms Table.Credit.case_20_8
#print axioms Table.Credit.checked21_8
#print axioms Table.Credit.case_21_8
#print axioms Table.Credit.checked22_8
#print axioms Table.Credit.case_22_8
#print axioms Table.Credit.checked23_8
#print axioms Table.Credit.case_23_8
#print axioms Table.Credit.checked19_9
#print axioms Table.Credit.case_19_9
#print axioms Table.Credit.checked20_9
#print axioms Table.Credit.case_20_9
#print axioms Table.Credit.checked21_9
#print axioms Table.Credit.case_21_9
#print axioms Table.Credit.checked22_9
#print axioms Table.Credit.case_22_9
#print axioms Table.Credit.checked23_9
#print axioms Table.Credit.case_23_9
#print axioms Reserve.border
#print axioms Reserve.line
#print axioms Reserve.cost
#print axioms Reserve.step
#print axioms Reserve.no_deficit
#print axioms Reserve.verified
#print axioms Reserve.funded
#print axioms Reserve.graph
#print axioms Reserve.safe8
#print axioms Reserve.safe9
#print axioms Reserve.paid8
#print axioms Reserve.paid9
#print axioms Reserve.from8
#print axioms Reserve.from9
#print axioms Reserve.barrier
#print axioms Credit.nested
#print axioms Credit.before
#print axioms Credit.explicit_iff
#print axioms Credit.conditional_iff
#print axioms Credit.kernel_remaining
#print axioms Credit.unknown_count
#print axioms Credit.evaluated_count
#print axioms Credit.external_count
#print axioms Credit.original
#print axioms Credit.with_certificate
#print axioms Credit.asymptotic

example : Claim 31 552 := Table.Credit.case_31_6
example : ¬Credit.waiting 31 6 := by decide +kernel
example : Credit.waiting 32 6 := by decide +kernel
example : Claim 23 476 := Table.Credit.case_23_7
example : ¬Credit.waiting 23 7 := by decide +kernel
example : Credit.waiting 24 7 := by decide +kernel
example : Claim 19 448 := Table.Credit.case_19_8
example : Claim 23 544 := Table.Credit.case_23_8
example : ¬Credit.waiting 23 8 := by decide +kernel
example : Credit.waiting 24 8 := by decide +kernel
example : Claim 19 504 := Table.Credit.case_19_9
example : Claim 23 612 := Table.Credit.case_23_9
example : ¬Credit.waiting 23 9 := by decide +kernel
example : Credit.waiting 24 9 := by decide +kernel
example : ¬Credit.unknown 128 8 := by decide +kernel
example : Credit.unknown 129 8 := by decide +kernel
example : Credit.unknown 15654 8 := by decide +kernel
example : ¬Credit.unknown 15655 8 := by decide +kernel
example : ¬Credit.unknown 128 9 := by decide +kernel
example : Credit.unknown 129 9 := by decide +kernel
example : Credit.unknown 139900 9 := by decide +kernel
example : ¬Credit.unknown 139901 9 := by decide +kernel
example : ¬Progress.rule 10 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 10 11 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 11 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 11 11 := by unfold Progress.rule; decide +kernel
example : Progress.rule 12 10 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 13 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 13 11 := by unfold Progress.rule; decide +kernel
example : Progress.rule 15 11 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 16 11 := by unfold Progress.rule; decide +kernel
