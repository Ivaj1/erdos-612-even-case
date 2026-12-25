import OddScalar

namespace E612.Odd
#print Claim
#print Eventual
#print Progress.rule
#print Progress.stop
#print Scalar.candidate
#print Scalar.obstruction
#print Phase.project
#print Phase.Box
#check @Scalar.degree
#check @Scalar.eventual
#check @Scalar.sharp
#check @Scalar.remaining
#check @Scalar.induction_step
#check @Mark.word_iff
#check @Mark.quadratic
#check @Scalar.search_iff
#check @Phase.project_iff
#check @Phase.interval
#check @Scalar.residual
#check @Scalar.Word.peak
#check @Scalar.Word.length
#check @Progress.pending_count

#print axioms Loads.tests
#print axioms Loads.bump_le
#print axioms Loads.pass_iff
#print axioms Loads.evaluate_iff
#print axioms Loads.strict
#print axioms Circuit.bounded
#print axioms Loads.witness_of_failure
#print axioms Loads.failure_of_witness
#print axioms Scalar.pivot
#print axioms Scalar.Word.refute
#print axioms Scalar.width_iff
#print axioms Scalar.Word.contacts
#print axioms Scalar.list_iff
#print axioms Scalar.Word.pair
#print axioms Scalar.Word.identity
#print axioms Scalar.Word.light
#print axioms Scalar.Word.drift
#print axioms Scalar.Word.excursion
#print axioms Scalar.Word.length
#print axioms Scalar.Word.aggregate
#print axioms Scalar.Flank.absorb
#print axioms Scalar.Word.peak
#print axioms Mark.adjacent
#print axioms Mark.sound
#print axioms Mark.complete
#print axioms Mark.to_word
#print axioms Mark.lift
#print axioms Mark.recover
#print axioms Circuit.detect
#print axioms Mark.vertices
#print axioms Mark.quadratic
#print axioms Mark.cycle_iff
#print axioms Mark.bounded_iff
#print axioms Mark.word_iff
#print axioms Mark.evaluate_iff
#print axioms Mark.same
#print axioms Phase.box_iff
#print axioms Phase.canonical
#print axioms Phase.of_bands
#print axioms Phase.project_iff
#print axioms Phase.change_rank
#print axioms Phase.Mix.interpolate
#print axioms Phase.interval
#print axioms Phase.barrier5
#print axioms Phase.barrier6
#print axioms Phase.barrier7
#print axioms Phase.barrier8
#print axioms Phase.barrier9
#print axioms Scalar.search_iff
#print axioms Scalar.no_small_caps
#print axioms Scalar.check_iff
#print axioms Scalar.certificate
#print axioms Scalar.Word.count
#print axioms Scalar.Word.sparse
#print axioms Scalar.wrap_word
#print axioms Scalar.bfs_word
#print axioms Scalar.individual
#print axioms Scalar.residual
#print axioms Scalar.same
#print axioms Scalar.solve_iff
#print axioms Scalar.degree
#print axioms Scalar.eventual
#print axioms Scalar.sharp
#print axioms Scalar.induction_step
#print axioms Scalar.remaining
#print axioms Progress.pending_count
#print axioms Scalar.widths13_10
#print axioms Scalar.widths13_12
#print axioms Scalar.widths13_13
#print axioms Scalar.widths14_10
#print axioms Scalar.widths14_12
#print axioms Scalar.widths14_13
#print axioms Scalar.widths15_10
#print axioms Scalar.widths15_12
#print axioms Scalar.widths15_13
#print axioms Scalar.widths16_10
#print axioms Scalar.widths16_11
#print axioms Scalar.widths16_12
#print axioms Scalar.widths16_13
#print axioms Scalar.widths17_10
#print axioms Scalar.widths17_11
#print axioms Scalar.widths17_12
#print axioms Scalar.widths17_13
#print axioms Scalar.widths18_10
#print axioms Scalar.widths18_11
#print axioms Scalar.widths18_12
#print axioms Scalar.widths19_10
#print axioms Scalar.widths19_11
#print axioms Scalar.widths19_12
#print axioms Scalar.widths20_10
#print axioms Scalar.widths20_11
#print axioms Scalar.widths20_12
#print axioms Scalar.widths21_10
#print axioms Scalar.widths21_11
#print axioms Scalar.widths21_12
#print axioms Scalar.widths22_10
#print axioms Scalar.widths22_11
#print axioms Scalar.widths23_10
#print axioms Scalar.widths23_11
#print axioms Scalar.widths23_12
#print axioms Scalar.widths24_10
#print axioms Scalar.widths24_11
#print axioms Scalar.widths25_10
#print axioms Scalar.widths25_11
#print axioms Scalar.widths26_10
#print axioms Scalar.widths26_11
#print axioms Scalar.widths27_10
#print axioms Scalar.widths27_11
#print axioms Scalar.widths28_10
#print axioms Scalar.widths28_11
#print axioms Scalar.widths29_10
#print axioms Scalar.widths29_11
#print axioms Scalar.widths30_10
#print axioms Scalar.widths30_11
#print axioms Scalar.widths31_10
#print axioms Scalar.widths31_11
#print axioms Scalar.widths32_10
#print axioms Scalar.widths33_10
#print axioms Scalar.widths34_10
#print axioms Scalar.widths35_10
#print axioms Scalar.widths35_11
#print axioms Scalar.widths36_10
#print axioms Scalar.widths36_11
#print axioms Scalar.widths37_10
#print axioms Scalar.widths37_11
#print axioms Scalar.widths38_10
#print axioms Scalar.widths38_11
#print axioms Scalar.widths39_10
#print axioms Scalar.widths40_10
#print axioms Scalar.widths41_10
#print axioms Scalar.widths42_10
#print axioms Scalar.widths43_10
#print axioms Scalar.widths44_10
#print axioms Scalar.widths45_10
#print axioms Scalar.widths46_10
#print axioms Scalar.widths47_10
#print axioms Scalar.widths48_10
#print axioms Scalar.widths49_10
#print axioms Scalar.widths50_10
#print axioms Scalar.widths52_10

open Scalar

-- The two individual pair budgets can hold even though the centre
-- cannot pay both at once. The period (1,2,10) has all three caps 3.
example : 10+1 ≤ 4*3 ∧ 10+2 ≤ 4*3 ∧ ¬contact 4 1 10 2 3 3 3 := by decide +kernel
example : checkAt 4 10 3 (unpack 4 3 0xA21) 1 = false := by decide +kernel
example : check 13 10 12 0 0 = false := by decide +kernel
example : solve 10 10 = false ∧ solve 10 11 = true := by decide +kernel
example : solve 13 10 = false ∧ solve 13 11 = true := by decide +kernel
example : solve 16 9 = true ∧ solve 16 11 = false := by decide +kernel
example : solve 12633107 9 = true := by decide +kernel
example : Progress.verdict 12633106 9 = none := by decide +kernel
example : Progress.verdict 948167 8 = none := by decide +kernel
example : Progress.verdict 17 6 = none := by decide +kernel
example : cutoff 9 = 13 ∧ cutoff 8 = 11 ∧ cutoff 7 = 10 ∧ cutoff 6 = 8 ∧ cutoff 5 = 7 :=
  by decide +kernel

example (n : ℕ) (h : Scalar.longEnough 127 5 n) :
    (n%3=0 → 60 ≤ n) ∧ (n%3≠0 → 80 ≤ n) := by
  unfold Scalar.longEnough at h
  split at h <;> omega
example : Mark.states 1900 (Mark.limit 127 1900) = 3481871841 := by decide +kernel

example (n : ℕ) (h : Scalar.longEnough 139 6 n) :
    (n%3=0 → 63 ≤ n) ∧ (n%3≠0 → 85 ≤ n) := by
  unfold Scalar.longEnough at h
  split at h <;> omega
example : Mark.states 2496 (Mark.limit 139 2496) = 8551006807 := by decide +kernel

example (n : ℕ) (h : Scalar.longEnough 756 7 n) :
    (n%3=0 → 333 ≤ n) ∧ (n%3≠0 → 442 ≤ n) := by
  unfold Scalar.longEnough at h
  split at h <;> omega
example : Mark.states 15869 (Mark.limit 756 15869) = 466409588023 := by decide +kernel

example (n : ℕ) (h : Scalar.longEnough 948167 8 n) :
    (n%3=0 → 406359 ≤ n) ∧ (n%3≠0 → 541810 ≤ n) := by
  unfold Scalar.longEnough at h
  split at h <;> omega
example : Mark.states 22756000 (Mark.limit 948167 22756000) = 1244876683249424601 := by decide +kernel

example (n : ℕ) (h : Scalar.longEnough 12633106 9 n) :
    (n%3=0 → 5329593 ≤ n) ∧ (n%3≠0 → 7106123 ≤ n) := by
  unfold Scalar.longEnough at h
  split at h <;> omega
example : Mark.states 341093853 (Mark.limit 12633106 341093853) = 352292711159511811693 := by decide +kernel

end E612.Odd
