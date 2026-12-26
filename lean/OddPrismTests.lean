import OddPrism

open E612.Odd

#print axioms Prism.part
#print axioms Prism.read
#print axioms Prism.Window.reflect
#print axioms Prism.Band.reflect
#print axioms Prism.checked
#print axioms Prism.Possible.swap
#print axioms Prism.leaf_ok
#print axioms Prism.every
#print axioms Prism.G_band
#print axioms Prism.fitted
#print axioms Prism.border
#print axioms Prism.line
#print axioms Prism.cost
#print axioms Prism.step
#print axioms Prism.no_deficit
#print axioms Prism.verified
#print axioms Prism.couple
#print axioms Prism.linked
#print axioms Prism.uniform
#print axioms Prism.T8.allRows
#print axioms Prism.T9.allRows
#print axioms Prism.good8
#print axioms Prism.safe8
#print axioms Prism.paid8
#print axioms Prism.good9
#print axioms Prism.safe9
#print axioms Prism.paid9
#print axioms Prism.from8
#print axioms Prism.from9
#print axioms Prism.nested
#print axioms Prism.before
#print axioms Prism.explicit_iff
#print axioms Prism.conditional_iff
#print axioms Prism.kernel_remaining
#print axioms Prism.kernel_count
#print axioms Prism.unknown_count
#print axioms Prism.evaluated_count
#print axioms Prism.external_count
#print axioms Prism.Balance.coupled_slide
#print axioms Prism.Balance.border
#print axioms Prism.Balance.line
#print axioms Prism.Balance.cost
#print axioms Prism.Balance.verified
#print axioms Prism.rank_obstruction
#print axioms Prism.index_ok
#print axioms Prism.index_complete
#print axioms Prism.missing
#print axioms Prism.kernel_answer
#print axioms Prism.external_answer
#print axioms Prism.original
#print axioms Prism.asymptotic
#print axioms Prism.with_certificate

example : ¬Prism.waiting 31 6 := by decide +kernel
example : Prism.waiting 32 6 := by decide +kernel
example : Prism.waiting 278 7 := by decide +kernel
example : ¬Prism.waiting 279 7 := by decide +kernel
example : Prism.waiting 295633 8 := by decide +kernel
example : ¬Prism.waiting 295634 8 := by decide +kernel
example : Prism.waiting 4991303 9 := by decide +kernel
example : ¬Prism.waiting 4991304 9 := by decide +kernel
example : Claim 295634 (8*(3*295634-1)) := Prism.from8 (by decide)
example : Claim 4991304 (9*(3*4991304-1)) := Prism.from9 (by decide)
example : ¬Progress.rule 10 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 10 11 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 11 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 11 11 := by unfold Progress.rule; decide +kernel
example : Progress.rule 12 10 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 13 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 13 11 := by unfold Progress.rule; decide +kernel
example : Progress.rule 15 11 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 16 11 := by unfold Progress.rule; decide +kernel

example : Prism.lookup 4991304 9 = .kernel true := by decide +kernel
example : Prism.lookup 295634 8 = .kernel true := by decide +kernel
example : Prism.lookup 10 10 = .kernel false := by decide +kernel
example : Prism.lookup 10 11 = .kernel true := by decide +kernel
example : Prism.lookup 11 10 = .kernel false := by decide +kernel
example : Prism.lookup 11 11 = .kernel true := by decide +kernel
example : Prism.lookup 200000 9 = .external := by decide +kernel
example : Prism.lookup 500 9 = .unknown := by decide +kernel
example : Prism.lookup 500 8 = .unknown := by decide +kernel
example : Prism.lookup 129 9 = .external := by decide +kernel
example : Prism.atIndex 0 = (19,6) := by decide +kernel
example : Prism.atIndex 6906874 = (6443718,9) := by decide +kernel
example : Prism.index 19 8 = 322 := by decide +kernel
example : Prism.index 19 9 = 463175 := by decide +kernel
example : Prism.root Prism.T9.cfg Prism.T9.vals 0 0 0 0 = false := by decide +kernel
example : Prism.root Prism.T8.cfg Prism.T8.vals 0 0 0 0 = false := by decide +kernel

-- Interval boundaries
#print axioms Prism.Reach.optimal8
#print axioms Prism.Reach.fixed9
#print axioms Prism.Reach.optimal9
#print axioms Prism.Reach.safe8
#print axioms Prism.Reach.paid8
#print axioms Prism.Reach.from8
#print axioms Prism.Reach.safe9
#print axioms Prism.Reach.paid9
#print axioms Prism.Reach.from9
example : ¬Prism.unknown 160 8 := by decide +kernel
example : Prism.unknown 161 8 := by decide +kernel
example : Prism.unknown 15179 8 := by decide +kernel
example : ¬Prism.unknown 15180 8 := by decide +kernel
example : ¬Prism.unknown 160 9 := by decide +kernel
example : Prism.unknown 161 9 := by decide +kernel
example : Prism.unknown 133481 9 := by decide +kernel
example : ¬Prism.unknown 133482 9 := by decide +kernel

-- Lookup at both endpoints of each of the fourteen inventory intervals.
example : Prism.lookup 19 6 = .kernel true := by decide +kernel
example : Prism.lookup 31 6 = .kernel true := by decide +kernel
example : Prism.lookup 32 6 = .external := by decide +kernel
example : Prism.lookup 80 6 = .external := by decide +kernel
example : Prism.lookup 19 7 = .kernel true := by decide +kernel
example : Prism.lookup 23 7 = .kernel true := by decide +kernel
example : Prism.lookup 24 7 = .external := by decide +kernel
example : Prism.lookup 278 7 = .external := by decide +kernel
example : Prism.lookup 19 8 = .kernel true := by decide +kernel
example : Prism.lookup 23 8 = .kernel true := by decide +kernel
example : Prism.lookup 24 8 = .external := by decide +kernel
example : Prism.lookup 160 8 = .external := by decide +kernel
example : Prism.lookup 161 8 = .unknown := by decide +kernel
example : Prism.lookup 15179 8 = .unknown := by decide +kernel
example : Prism.lookup 15180 8 = .external := by decide +kernel
example : Prism.lookup 295633 8 = .external := by decide +kernel
example : Prism.lookup 295634 8 = .kernel true := by decide +kernel
example : Prism.lookup 462871 8 = .kernel true := by decide +kernel
example : Prism.lookup 19 9 = .kernel true := by decide +kernel
example : Prism.lookup 23 9 = .kernel true := by decide +kernel
example : Prism.lookup 24 9 = .external := by decide +kernel
example : Prism.lookup 160 9 = .external := by decide +kernel
example : Prism.lookup 161 9 = .unknown := by decide +kernel
example : Prism.lookup 133481 9 = .unknown := by decide +kernel
example : Prism.lookup 133482 9 = .external := by decide +kernel
example : Prism.lookup 4991303 9 = .external := by decide +kernel
example : Prism.lookup 4991304 9 = .kernel true := by decide +kernel
example : Prism.lookup 6443718 9 = .kernel true := by decide +kernel
