import OddRim
open E612.Odd

#print axioms Rim.border
#print axioms Rim.decode
#print axioms Rim.check
#print axioms Rim.cost
#print axioms Rim.step
#print axioms Rim.no_deficit
#print axioms Rim.verified
#print axioms Rim.corner8
#print axioms Rim.corner9
#print axioms Rim.interval8
#print axioms Rim.interval9
#print axioms Rim.row8
#print axioms Rim.floor8
#print axioms Rim.row9
#print axioms Rim.floor9
#print axioms Rim.nested
#print axioms Rim.before
#print axioms Rim.explicit_iff
#print axioms Rim.conditional_iff
#print axioms Rim.kernel_remaining
#print axioms Rim.unknown_count
#print axioms Rim.evaluated_count
#print axioms Rim.kernel_count
#print axioms Rim.external_count
#print axioms Rim.floor_rank8
#print axioms Rim.floor_rank9
#print axioms Rim.line
#print axioms Rim.reach8
#print axioms Rim.optimal8
#print axioms Rim.reach9
#print axioms Rim.optimal9
#print axioms Rim.bounds
#print axioms Rim.point
#print axioms Rim.safe8
#print axioms Rim.safe9
#print axioms Rim.fits8
#print axioms Rim.fits9
#print axioms Rim.index_ok
#print axioms Rim.index_complete
#print axioms Rim.missing
#print axioms Rim.kernel_answer
#print axioms Rim.external_answer
#print axioms Rim.wide
#print axioms Rim.positive
#print axioms Rim.phase
#print axioms Rim.allow
#print axioms Rim.feasible
#print axioms Rim.original
#print axioms Rim.with_certificate
#print axioms Rim.asymptotic
#print axioms Rim.complete_tail

example : Claim 11433 (8*(3*11433-1)) := Rim.interval8 (by decide)
example : Claim 99981 (9*(3*99981-1)) := Rim.interval9 (by decide)
example : ¬Claim 99981 (10*(3*99981-1)) :=
  fun h => (by decide : ¬(10 ≤ 9)) ((Rim.complete_tail (r:=99981) (t:=10) (by decide) (by decide)).mp h)

-- Check the exact endpoints before and after the two new intervals.
example : Rim.lookup 23 8 = .kernel true := by decide +kernel
example : Rim.lookup 24 8 = .external := by decide +kernel
example : Rim.lookup 192 8 = .external := by decide +kernel
example : Rim.lookup 193 8 = .unknown := by decide +kernel
example : Rim.lookup 11432 8 = .unknown := by decide +kernel
example : Rim.lookup 11433 8 = .kernel true := by decide +kernel
example : Rim.lookup 14060 8 = .kernel true := by decide +kernel
example : Rim.lookup 14061 8 = .kernel true := by decide +kernel
example : Rim.lookup 23 9 = .kernel true := by decide +kernel
example : Rim.lookup 24 9 = .external := by decide +kernel
example : Rim.lookup 192 9 = .external := by decide +kernel
example : Rim.lookup 193 9 = .unknown := by decide +kernel
example : Rim.lookup 99980 9 = .unknown := by decide +kernel
example : Rim.lookup 99981 9 = .kernel true := by decide +kernel
example : Rim.lookup 103275 9 = .kernel true := by decide +kernel
example : Rim.lookup 103276 9 = .kernel true := by decide +kernel

example : Rim.lookup 31 6 = .kernel true := by decide +kernel
example : Rim.lookup 32 6 = .external := by decide +kernel
example : Rim.lookup 80 6 = .external := by decide +kernel
example : Rim.lookup 81 6 = .kernel true := by decide +kernel
example : Rim.lookup 23 7 = .kernel true := by decide +kernel
example : Rim.lookup 24 7 = .external := by decide +kernel
example : Rim.lookup 278 7 = .external := by decide +kernel
example : Rim.lookup 279 7 = .kernel true := by decide +kernel
example : ¬Progress.rule 10 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 10 11 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 11 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 11 11 := by unfold Progress.rule; decide +kernel
example : Progress.rule 12 10 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 13 10 := by unfold Progress.rule; decide +kernel
example : Progress.rule 13 11 := by unfold Progress.rule; decide +kernel
example : Progress.rule 15 11 := by unfold Progress.rule; decide +kernel
example : ¬Progress.rule 16 11 := by unfold Progress.rule; decide +kernel
example : Rim.lookup 10 10 = .kernel false := by decide +kernel
example : Rim.lookup 10 11 = .kernel true := by decide +kernel
example : Rim.lookup 11 10 = .kernel false := by decide +kernel
example : Rim.lookup 11 11 = .kernel true := by decide +kernel
example : Rim.atIndex 0 = (19,6) := by decide +kernel
example : Rim.atIndex 6906874 = (6443718,9) := by decide +kernel
example : Rim.index 19 8 = 322 := by decide +kernel
example : Rim.index 19 9 = 463175 := by decide +kernel

-- A rank one below the threshold fails the gate test. Changing the
-- offset instead fails the rim test. Neither constitutes a graph witness.
set_option maxHeartbeats 20000000
example : ¬Rim.Safe {Rim.eight with rank := 11432} := by decide +kernel
example : ¬Rim.Safe {Rim.nine with rank := 99980} := by decide +kernel
example : ¬Rim.FitsPad {Rim.eight with offset := 142} Vary.prices8 Rim.p8 := by decide +kernel
example : ¬Rim.FitsPad {Rim.nine with offset := 805} Vary.prices9 Rim.p9 := by decide +kernel
example : Rim.ceiling {Rim.p8 with top := 711487} (Weave.cell Weave.Rated.U8.data 0 4278) = false :=
  by decide +kernel
example : Rim.ceiling {Rim.p9 with top := 792953} (Weave.cell Weave.Rated.U9.data 0 4798) = false :=
  by decide +kernel
