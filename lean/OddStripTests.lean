import OddStrip
open E612.Odd

#print axioms Cross.Strip.Block.sizeAt
#print axioms Cross.Strip.Block.valid
#print axioms Cross.Strip.Block.claim
#print axioms Cross.Strip.spaced
#print axioms Cross.Strip.once
#print axioms Cross.Strip.cycle
#print axioms Cross.Strip.claim
#print axioms Cross.Strip.Mesh.eightChecked
#print axioms Cross.Strip.Mesh.middleChecked
#print axioms Cross.Strip.Mesh.nineChecked
#print axioms Cross.Strip.flip
#print axioms Cross.Strip.below
#print axioms Cross.Strip.active
#print axioms Cross.Strip.End.data
#print axioms Cross.Strip.End.room
#print axioms Cross.Strip.End.bound
#print axioms Cross.Strip.End.coarse
#print axioms Cross.Strip.End.large
#print axioms Cross.Strip.End.square
#print axioms Cross.Strip.End.pay
#print axioms Cross.Strip.Mesh.higher
#print axioms Cross.Strip.Mesh.unbounded
#print axioms Cross.Strip.least_le
#print axioms Cross.Strip.least_pos
#print axioms Cross.Strip.Path.seven
#print axioms Cross.Strip.Path.budget
#print axioms Cross.Strip.Path.frontier
#print axioms Cross.Strip.Smooth.lift
#print axioms Cross.Strip.Block.pay
#print axioms Cross.Strip.err
#print axioms Cross.Strip.Path.move_at
#print axioms Cross.Strip.chain_covers
#print axioms Cross.Strip.exact_chain
#print axioms Cross.Strip.covered
#print axioms Cross.Strip.Valid.off
#print axioms Cross.Strip.transfer
#print axioms Cross.Strip.block_iff
#print axioms Cross.Strip.strip_iff
#print axioms Cross.Strip.kernel_iff
#print axioms Cross.Strip.kernel_answer
#print axioms Cross.Strip.external_iff
#print axioms Cross.Strip.external_count
#print axioms Cross.Strip.explicit_iff
#print axioms Cross.Strip.Path.basics
#print axioms Cross.Strip.Path.omit_equal
#print axioms Cross.Strip.Path.narrow
#print axioms Cross.Strip.Path.inside
#print axioms Cross.Strip.Path.cheap
#print axioms Cross.Strip.Smooth.right
#print axioms Cross.Strip.Smooth.up
#print axioms Cross.Strip.Smooth.slant
#print axioms Cross.Strip.Smooth.jump
#print axioms Cross.Strip.tail
#print axioms Cross.Strip.Smooth.autoPaid
#print axioms Cross.Strip.size
#print axioms Cross.Strip.valid
#print axioms Cross.Strip.nine
#print axioms Cross.Strip.Slope.reflect
#print axioms Cross.Strip.Path.outside
#print axioms Cross.Strip.Path.derivative
#print axioms Cross.Strip.Path.along
#print axioms Cross.Strip.original
#print axioms Cross.Strip.asymptotic
#print axioms Rim.kernel_remaining
#print axioms Rim.kernel_count
#print axioms Progress.necessary_rule
#print axioms Cross.eight
#print axioms Cross.Nine.nine
#print axioms Cross.c11_answer

open Cross.Strip

example : lookup 10 10 = .kernel false := by decide +kernel
example : lookup 11 10 = .kernel false := by decide +kernel
example : lookup 12 10 = .kernel true := by decide +kernel
example : lookup 11 11 = .kernel true := by decide +kernel
example : lookup 2 999 = .kernel true := by decide +kernel
example : lookup 9 10 = .kernel true := by decide +kernel
example : lookup 32 6 = .c11 := by decide +kernel
example : lookup 23 7 = .kernel true := by decide +kernel
example : lookup 24 7 = .c11 := by decide +kernel
example : lookup 278 7 = .c11 := by decide +kernel
example : lookup 192 8 = .c11 := by decide +kernel
example : lookup 193 8 = .oldSurface := by decide +kernel
example : lookup 11432 8 = .oldSurface := by decide +kernel
example : lookup 11433 8 = .kernel true := by decide +kernel
example : lookup 192 9 = .c11 := by decide +kernel
example : lookup 193 9 = .block := by decide +kernel
example : lookup 1599 9 = .block := by decide +kernel
example : lookup 1600 9 = .strip := by decide +kernel
example : lookup 2999 9 = .strip := by decide +kernel
example : lookup 3000 9 = .oldSurface := by decide +kernel
example : lookup 99980 9 = .oldSurface := by decide +kernel
example : lookup 99981 9 = .kernel true := by decide +kernel
example : chain 193 [(193,195),(197,1599)]=false := by decide +kernel
example : chain 193 [(193,195),(195,1599)]=false := by decide +kernel
example : Mesh.good Mesh.middle 0=false := by decide +kernel
example : Mesh.valid Mesh.eight ⟨7,0,20,1⟩=false := by decide +kernel
example : Mesh.vertex Mesh.nine ⟨10,10,Cross.Strip.Mesh.unit+1⟩=false := by decide +kernel

-- Disjoint rows of the published formula, independent of certificate data.
example (r t : ℕ) (hr : 2 ≤ r) : Progress.rule r t ↔
    r=2 ∨ (r=3 ∧ t≤21) ∨ (r=4 ∧ t≤16) ∨
    ((r=5 ∨ r=6) ∧ t≤14) ∨ (r=7 ∧ t≤13) ∨
    ((r=8 ∨ r=9 ∨ r=12) ∧ t≤11) ∨
    ((r=10 ∨ r=11 ∨ r=13 ∨ r=14 ∨ r=15) ∧ (t≤9 ∨ t=11)) ∨
    (16≤r ∧ t≤9) := by
  unfold Progress.rule
  omega
