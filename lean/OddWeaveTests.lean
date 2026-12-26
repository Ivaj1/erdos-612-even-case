import OddWeave
open E612.Odd

#print axioms Vary.border
#print axioms Vary.line
#print axioms Vary.cost
#print axioms Vary.step
#print axioms Vary.no_deficit
#print axioms Vary.verified
#print axioms Vary.graph
#print axioms Vary.safe8
#print axioms Vary.safe9
#print axioms Vary.paid8
#print axioms Vary.paid9
#print axioms Vary.enough8
#print axioms Vary.enough9
#print axioms Vary.from8
#print axioms Weave.Rated.U9.anchored
#print axioms Weave.Rated.U9.lower_ok
#print axioms Vary.price_bound
#print axioms Vary.Shift.crossing9
#print axioms Vary.Shift.reach_floor
#print axioms Vary.Shift.rank_floor
#print axioms Weave.price_floor
#print axioms Vary.weighted
#print axioms Vary.ceiling9
#print axioms Vary.crossing9
#print axioms Vary.reach_floor
#print axioms Vary.rank_floor
#print axioms Vary.Eight.rank_obstruction
#print axioms Vary.Eight.rank_floor
#print axioms Weave.incoming
#print axioms Weave.fixed_node
#print axioms Weave.fixed_chart
#print axioms Weave.fixed_rows
#print axioms Weave.check8
#print axioms Weave.check9
#print axioms Weave.Rated.atEnd
#print axioms Weave.Rated.leaf_ok
#print axioms Weave.Rated.every
#print axioms Weave.Rated.move
#print axioms Weave.Rated.located
#print axioms Weave.Rated.certificate
#print axioms Weave.Rated.lower_ok
#print axioms Weave.Rated.all_slopes
#print axioms Weave.Rated.graph
#print axioms Weave.Rated.check8
#print axioms Weave.Rated.check9
#print axioms Weave.T8.geometry_ok
#print axioms Weave.T8.rows_ok
#print axioms Weave.T9.geometry_ok
#print axioms Weave.T9.rows_ok
#print axioms Weave.Rated.U8.geometry_ok
#print axioms Weave.Rated.U8.rows_ok
#print axioms Weave.Rated.U9.geometry_ok
#print axioms Weave.Rated.U9.rows_ok
#print axioms Weave.valid8
#print axioms Weave.valid9
#print axioms Weave.from8
#print axioms Weave.from9
#print axioms Weave.covered8
#print axioms Weave.covered9
#print axioms Weave.interval8
#print axioms Weave.interval9
#print axioms Weave.nested
#print axioms Weave.before
#print axioms Weave.explicit_iff
#print axioms Weave.conditional_iff
#print axioms Weave.kernel_remaining
#print axioms Weave.kernel_count
#print axioms Weave.unknown_count
#print axioms Weave.evaluated_count
#print axioms Weave.external_count
#print axioms Weave.index_ok
#print axioms Weave.index_complete
#print axioms Weave.missing
#print axioms Weave.external_answer
#print axioms Weave.kernel_answer
#print axioms Weave.original
#print axioms Weave.with_certificate
#print axioms Weave.asymptotic

example : Claim 14061 (8*(3*14061-1)) := Weave.interval8 (by decide)
example : Claim 15180 (8*(3*15180-1)) := Weave.from8 (by decide)
example : Weave.lookup 23 8 = .kernel true := by decide +kernel
example : Weave.lookup 24 8 = .external := by decide +kernel
example : Weave.lookup 160 8 = .external := by decide +kernel
example : Weave.lookup 161 8 = .external := by decide +kernel
example : Weave.lookup 192 8 = .external := by decide +kernel
example : Weave.lookup 193 8 = .unknown := by decide +kernel
example : Weave.lookup 14060 8 = .unknown := by decide +kernel
example : Weave.lookup 14061 8 = .kernel true := by decide +kernel
example : Weave.lookup 15179 8 = .kernel true := by decide +kernel
example : Weave.lookup 15180 8 = .kernel true := by decide +kernel
example : Claim 103276 (9*(3*103276-1)) := Weave.interval9 (by decide)
example : Claim 133482 (9*(3*133482-1)) := Weave.from9 (by decide)
example : Weave.lookup 23 9 = .kernel true := by decide +kernel
example : Weave.lookup 24 9 = .external := by decide +kernel
example : Weave.lookup 160 9 = .external := by decide +kernel
example : Weave.lookup 161 9 = .external := by decide +kernel
example : Weave.lookup 192 9 = .external := by decide +kernel
example : Weave.lookup 193 9 = .unknown := by decide +kernel
example : Weave.lookup 103275 9 = .unknown := by decide +kernel
example : Weave.lookup 103276 9 = .kernel true := by decide +kernel
example : Weave.lookup 133481 9 = .kernel true := by decide +kernel
example : Weave.lookup 133482 9 = .kernel true := by decide +kernel
example : Weave.lookup 31 6 = .kernel true := by decide +kernel
example : Weave.lookup 32 6 = .external := by decide +kernel
example : Weave.lookup 80 6 = .external := by decide +kernel
example : Weave.lookup 81 6 = .kernel true := by decide +kernel
example : Weave.lookup 23 7 = .kernel true := by decide +kernel
example : Weave.lookup 24 7 = .external := by decide +kernel
example : Weave.lookup 278 7 = .external := by decide +kernel
example : Weave.lookup 279 7 = .kernel true := by decide +kernel
example : ¬Progress.rule 10 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 10 11 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 11 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 11 11 := by unfold Progress.rule; decide +kernel
example : Progress.rule 12 10 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 13 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 13 11 := by unfold Progress.rule; decide +kernel
example : Progress.rule 15 11 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 16 11 := by unfold Progress.rule; decide +kernel
example : Weave.lookup 10 10 = .kernel false := by decide +kernel
example : Weave.lookup 10 11 = .kernel true := by decide +kernel
example : Weave.lookup 11 10 = .kernel false := by decide +kernel
example : Weave.lookup 11 11 = .kernel true := by decide +kernel
example : Weave.atIndex 0 = (19,6) := by decide +kernel
example : Weave.atIndex 6906874 = (6443718,9) := by decide +kernel
example : Weave.index 19 8 = 322 := by decide +kernel
example : Weave.index 19 9 = 463175 := by decide +kernel

-- Two negative controls on altered data, independent of the real input files.
example : Weave.Rated.batch Weave.Rated.U9.cfg Weave.Rated.U9.vals
    { Weave.Rated.U9.data with entries := fun _ => 0 } 0 0 1 = false := by decide +kernel
example : Weave.Rated.block Weave.Rated.U8.cfg
    { Weave.Rated.U8.data with cuts := fun _ => 0 } 0 1 = false := by decide +kernel
