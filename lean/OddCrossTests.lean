import OddCross
open E612.Odd

#print axioms Cross.gap_eq
#print axioms Cross.gaps
#print axioms Cross.halves
#print axioms Cross.positive
#print axioms Cross.End.data
#print axioms Cross.End.bound
#print axioms Cross.End.coarse
#print axioms Cross.shift
#print axioms Cross.edge_eq
#print axioms Cross.spaced
#print axioms Cross.once
#print axioms Cross.window
#print axioms Cross.cycle
#print axioms Cross.claim
#print axioms Cross.End.large
#print axioms Cross.End.ordinary
#print axioms Cross.End.near
#print axioms Cross.End.pay
#print axioms Cross.err
#print axioms Cross.Eight.move_at
#print axioms Cross.Valid.off
#print axioms Cross.transfer
#print axioms Cross.missing
#print axioms Cross.surface_iff
#print axioms Cross.kernel_answer
#print axioms Cross.c11_answer
#print axioms Cross.surface_answer
#print axioms Cross.unknown_count
#print axioms Cross.surface_count
#print axioms Cross.external_count
#print axioms Cross.Eight.basics
#print axioms Cross.Eight.omit_equal
#print axioms Cross.Eight.narrow
#print axioms Cross.Eight.inside
#print axioms Cross.Eight.cheap
#print axioms Cross.size
#print axioms Cross.valid
#print axioms Cross.eight
#print axioms Cross.Slope.reflect
#print axioms Cross.Eight.outside
#print axioms Cross.Eight.derivative
#print axioms Cross.Eight.along
#print axioms Cross.original
#print axioms Cross.original9
#print axioms Cross.asymptotic9
#print axioms Cross.Nine.spaced
#print axioms Cross.Nine.once
#print axioms Cross.Nine.cycle
#print axioms Cross.Nine.claim
#print axioms Cross.Nine.flip
#print axioms Cross.Nine.below
#print axioms Cross.Nine.active
#print axioms Cross.Nine.End.data
#print axioms Cross.Nine.End.room
#print axioms Cross.Nine.End.bound
#print axioms Cross.Nine.End.coarse
#print axioms Cross.Nine.End.large
#print axioms Cross.Nine.End.pay
#print axioms Cross.Nine.err
#print axioms Cross.Nine.Path.move_at
#print axioms Cross.Nine.Valid.off
#print axioms Cross.Nine.transfer
#print axioms Cross.Nine.Path.basics
#print axioms Cross.Nine.Path.omit_equal
#print axioms Cross.Nine.Path.narrow
#print axioms Cross.Nine.Path.inside
#print axioms Cross.Nine.Path.cheap
#print axioms Cross.Nine.size
#print axioms Cross.Nine.valid
#print axioms Cross.Nine.nine
#print axioms Cross.Nine.Slope.reflect
#print axioms Cross.Nine.Path.outside
#print axioms Cross.Nine.Path.derivative
#print axioms Cross.Nine.Path.along
#print axioms Cross.asymptotic
#print axioms Cross.Limit.round
#print axioms Cross.Limit.seats
#print axioms Cross.Limit.fit
#print axioms Cross.Limit.Clear.rev
#print axioms Cross.Limit.Clear.real
#print axioms Cross.Limit.advance
#print axioms Cross.Limit.span
#print axioms Cross.Limit.clear_of_inside
#print axioms Cross.Limit.track
#print axioms Cross.Limit.obstruction
#print axioms Cross.Limit.no_price
#print axioms Cross.separation

#print axioms Rim.kernel_remaining
#print axioms Rim.kernel_count
#print axioms Scalar.width_iff
#print axioms Port.frame_iff

example : Cross.lookup 193 8 = .surface := by decide +kernel
example : Cross.lookup 11432 8 = .surface := by decide +kernel
example : Cross.lookup 11433 8 = .kernel true := by decide +kernel
example : Cross.lookup 192 8 = .c11 := by decide +kernel
example : Cross.lookup 192 9 = .c11 := by decide +kernel
example : Cross.lookup 2999 9 = .unknown := by decide +kernel
example : Cross.lookup 3000 9 = .surface := by decide +kernel
example : Cross.lookup 193 9 = .unknown := by decide +kernel
example : Cross.lookup 99980 9 = .surface := by decide +kernel
example : Cross.lookup 99981 9 = .kernel true := by decide +kernel
example : Cross.lookup 10 10 = .kernel false := by decide +kernel
example : Cross.lookup 11 10 = .kernel false := by decide +kernel
example : Cross.lookup 12 10 = .kernel true := by decide +kernel
example : Cross.lookup 11 11 = .kernel true := by decide +kernel
example : Cross.lookup 2 70 = .kernel true := by decide +kernel
