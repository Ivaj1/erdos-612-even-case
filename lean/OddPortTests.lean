import OddPort
import Odd.PortResidue
open E612.Odd

#print axioms Port.Band.rank
#print axioms Port.Band.balance
#print axioms Port.Band.small
#print axioms Port.locate
#print axioms Port.thin
#print axioms Port.fits
#print axioms Port.pack
#print axioms Port.obstruction8
#print axioms Port.excluded8
#print axioms Port.obstruction9
#print axioms Port.excluded9
#print axioms Port.vertices
#print axioms Port.cycle_iff
#print axioms Port.bounded_iff
#print axioms Port.evaluate_iff
#print axioms Port.same
#print axioms Port.word_iff
#print axioms Port.dual
#print axioms Port.easier
#print axioms Port.frame
#print axioms Port.outer
#print axioms Port.mirror
#print axioms Port.block
#print axioms Port.six_per
#print axioms Port.realize
#print axioms Port.frame_iff
#print axioms Port.twice
#print axioms Port.reverse
#print axioms Port.marks
#print axioms Port.lift
#print axioms Port.recover
#print axioms Port.restrict
#print axioms Port.obstruction_band
#print axioms Port.ends_iff
#print axioms Port.interval
#print axioms Port.needs_slope
#print axioms Port.telescope
#print axioms Port.finish
#print axioms Port.passage
#print axioms Port.necessary
#print axioms Port.sufficient
#print axioms Port.price_iff
#print axioms Port.holes8
#print axioms Port.holes9
#print axioms Port.gate
#print axioms Port.charge
#print axioms Port.deposit
#print axioms Port.neutral
#print axioms Port.clear
#print axioms Port.compatible
#print axioms Port.Seam.flip
#print axioms Port.marked
#print axioms Port.seam
#print axioms Port.swap
#print axioms Port.flip
#print axioms Port.check
#print axioms Port.path
#print axioms Port.excludes
#print axioms Port.band
#print axioms Port.limit
#print axioms Port.compression
#print axioms Port.original
#print axioms Port.exact_local
#print axioms Port.asymptotic
#print axioms Port.must_pay
#print axioms Port.fixed8
#print axioms Port.fixed9
#print axioms Rim.kernel_remaining
#print axioms Rim.unknown_count
#print axioms Rim.external_count
#print axioms Rim.kernel_count
#print axioms Rim.complete_tail

example : Port.states 274360 8 = 12947073641163 := by decide +kernel
example : Port.states 2699451 9 = 1340815065756814 := by decide +kernel
example : Mark.states 274360 24 = 180957936240441 := by decide +kernel
example : Mark.states 2699451 27 = 22065152277780613 := by decide +kernel
example : Port.path8.length = 650 ∧ Port.mass (2987,12) Port.path8 + 1 = 249*8*650 := by
  decide +kernel
example : Port.path9.length = 638 ∧ Port.mass (3260,14) Port.path9 + 1 = 249*9*638 := by
  decide +kernel
example : Port.Frame 195 (8*(3*195-1)) 1560 1560 1564 6 12 8 := by decide +kernel
example : ¬Port.Frame 196 (8*(3*196-1)) 1568 1568 1572 6 12 8 := by decide +kernel
example : ¬Port.Frame 193 (9*(3*193-1)) 1737 1737 1746 6 18 9 := by decide +kernel
example : Port.Frame 194 (9*(3*194-1)) 1746 1746 1755 6 18 9 := by decide +kernel
example : Rim.lookup 192 8 = .external := by decide +kernel
example : Rim.lookup 192 9 = .external := by decide +kernel
example : Rim.lookup 193 8 = .unknown := by decide +kernel
example : Rim.lookup 193 9 = .unknown := by decide +kernel
example : Rim.lookup 249 9 = .unknown := by decide +kernel
example : Rim.lookup 11432 8 = .unknown := by decide +kernel
example : Rim.lookup 11433 8 = .kernel true := by decide +kernel
example : Rim.lookup 99980 9 = .unknown := by decide +kernel
example : Rim.lookup 99981 9 = .kernel true := by decide +kernel
example : Rim.lookup 10 10 = .kernel false := by decide +kernel
example : Rim.lookup 10 11 = .kernel true := by decide +kernel
example : Rim.lookup 11 10 = .kernel false := by decide +kernel
example : Rim.lookup 11 11 = .kernel true := by decide +kernel
