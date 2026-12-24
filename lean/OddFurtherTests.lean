import OddFurther

/-! Inspect the quantifiers and audit both new and inherited dependencies.
The numerical examples deliberately exercise the different shortcuts. -/
namespace E612.Odd
#print Claim
#print Eventual
#check @improved_original
#check @improved_eventual
#check @improved_sharp
#check @large_true_range
#check @mem_residual
#check @large_residual
#check @Replace.equivalent

#print axioms relax_iff
#print axioms odd_iff
#print axioms eppt_ii
#print axioms original
#print axioms switches
#print axioms Grouped.dimensions
#print axioms Grouped.exact_iff
#print axioms Profile.same
#print axioms Replace.bounds
#print axioms Replace.exact_iff
#print axioms Replace.equivalent
#print axioms Grid.verified
#print axioms Grid.claim
#print axioms Four.verified
#print axioms Four.claim
#print axioms Five.verified
#print axioms Five.claim
#print axioms Stroke.verified_book
#print axioms Stroke.negative
#print axioms Stroke.tail
#print axioms divisor
#print axioms multiple
#print axioms Stroke.frontier_false
#print axioms Stroke.threshold_false
#print axioms Stroke.medium_table
#print axioms medium_false
#print axioms extra_residual
#print axioms medium_residual
#print axioms first_three
#print axioms third
#print axioms fourth
#print axioms first_four
#print axioms fifth
#print axioms first_five
#print axioms large_false
#print axioms large_true_range
#print axioms mem_residual
#print axioms residual_bounds
#print axioms small_residual
#print axioms large_residual
#print axioms reaches
#print axioms agrees
#print axioms improved_iff
#print axioms improved_original
#print axioms eventual_iff
#print axioms improved_eventual
#print axioms improved_sharp
#print axioms report_none
#print axioms report_some

example : improved 10 10 = false ∧ improved 10 11 = true ∧
    improved 11 10 = false ∧ improved 11 11 = true ∧ improved 12 10 = true := by
  decide +kernel
example : Claim 13 114 := third (by decide)
example : Claim 15 132 := third (by decide)
example : Claim 16 141 := third (by decide)
example : Eventual 64 764 := by
  rw [improved_eventual (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Eventual 1024 30710 := by
  rw [improved_eventual (by decide) (by decide) (by decide)]
  decide +kernel
example : report 384 12 = some false ∧ report 384 13 = none ∧
    report 384 14 = some false ∧ report 384 214 = some false := by decide +kernel
example : improved 330 108 = false := by decide +kernel
example : improved 720 102 = false := by decide +kernel
example : ¬Claim 1024 30710 := large_false (t:=10) (by decide) (by decide)
example : ¬Claim 1024 (419 * 3071) := large_false (t:=419) (by decide) (by decide)
example : 4 ∈ residual 63 := small_residual (by decide) (by decide) (by decide) (by decide)
example : Claim 507 7600 := fifth (by decide)
example : report 506 5 = none ∧ report 507 5 = some true := by decide +kernel
example : 4 ∉ residual 64 := by
  rw [mem_residual]; omega
example : 9 ∈ residual 1024 := (large_residual (by decide)).mpr (by decide)
example : 10 ∉ residual 1024 := by rw [large_residual (by decide)]; decide
example : Replace.limit 13 3 = 188 ∧ Replace.limit 13 5 = 314 := by decide +kernel

example : report 13 3 = some true ∧ report 63 4 = none ∧ report 64 4 = some true ∧
    report 1024 6 = none ∧ report 1024 10 = some false := by decide +kernel

end E612.Odd
