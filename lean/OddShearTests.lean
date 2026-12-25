import OddShear
import OddMirror

namespace E612.Odd
#print Claim
#print Eventual
#print Progress.rule
#print Shear.waiting
#print Shear.stop
#print Flux.passes
#print Flux.cost
#print Mirror.reduced
#check Mirror.threshold
#check Mirror.equivalent
#check Mirror.cap_eq
#check Mirror.truncate
#check Mirror.exact_reduction
#check Mirror.sufficient
#check Shear.original
#check Shear.sharp
#check Shear.explicit_original
#check Shear.explicit_eventual
#check Shear.remaining_iff
#check Shear.solved_count
#check Shear.pending_count
#check Shear.Limits.exact8
#check Shear.Limits.exact9
#check Shear.Limits.free8
#check Shear.Limits.free9
#check Flux.graph
#check Flux.test
#check Flux.Barrier.survives
#check Flux.Barrier.illegal
#check Flux.Dual.failure

#print axioms Mirror.equality
#print axioms Mirror.threshold
#print axioms Mirror.equivalent
#print axioms Mirror.graph
#print axioms Mirror.budget
#print axioms Mirror.duality
#print axioms Mirror.extend
#print axioms Mirror.cap_eq
#print axioms Mirror.finite_vertices
#print axioms Mirror.truncate
#print axioms Mirror.exact_reduction
#print axioms Mirror.sufficient
#print axioms Mesh.Lip.border_pay
#print axioms Mesh.Lip.step
#print axioms Mesh.Lip.five
#print axioms Mesh.Lip.six
#print axioms Mesh.Lip.seven
#print axioms Shear.Band.reflect
#print axioms Shear.fitted
#print axioms Shear.coupons
#print axioms Shear.line
#print axioms Shear.verified
#print axioms Shear.eight
#print axioms Shear.nine
#print axioms Shear.Limits.exact8
#print axioms Shear.Limits.exact9
#print axioms Shear.Limits.free8
#print axioms Shear.Limits.free9
#print axioms Flux.energy
#print axioms Flux.pressure
#print axioms Flux.travel
#print axioms Flux.tangent
#print axioms Flux.upper
#print axioms Flux.test
#print axioms Flux.graph
#print axioms Flux.Barrier.entries
#print axioms Flux.Barrier.averages
#print axioms Flux.Barrier.deficit
#print axioms Flux.Barrier.survives
#print axioms Flux.Barrier.illegal
#print axioms Flux.Dual.eight
#print axioms Flux.Dual.nine
#print axioms Flux.Dual.obstruction
#print axioms Flux.Dual.derivative
#print axioms Flux.Dual.failure
#print axioms Shear.original
#print axioms Shear.explicit_original
#print axioms Shear.explicit_eventual
#print axioms Shear.sharp
#print axioms Shear.large_iff
#print axioms Shear.explicit_iff
#print axioms Shear.remaining_iff
#print axioms Shear.residual
#print axioms Shear.verdict_some
#print axioms Shear.verdict_none
#print axioms Shear.gain
#print axioms Shear.pending_count
#print axioms Shear.solved_count

example : Mirror.first 18 477 157 262 14 = 10 := by decide +kernel
example : Mirror.first 18 477 100 395 19 = 19 := by decide +kernel
example : Shear.verdict 2 400 = some true := by decide +kernel
example : Shear.verdict 10 10 = some false := by decide +kernel
example : Shear.verdict 10 11 = some true := by decide +kernel
example : Shear.verdict 11 10 = some false := by decide +kernel
example : Shear.verdict 11 11 = some true := by decide +kernel
example : Shear.pending 17 = [] := by decide +kernel
example : Shear.pending 18 = [5,6,7,8,9] := by decide +kernel
example : Shear.pending 98 = [5,6,7,8,9] := by decide +kernel
example : Shear.pending 99 = [6,7,8,9] := by decide +kernel
example : Shear.pending 133 = [6,7,8,9] := by decide +kernel
example : Shear.pending 134 = [7,8,9] := by decide +kernel
example : Shear.pending 517 = [7,8,9] := by decide +kernel
example : Shear.pending 518 = [8,9] := by decide +kernel
example : Shear.pending 462871 = [8,9] := by decide +kernel
example : Shear.pending 462872 = [9] := by decide +kernel
example : Shear.pending 6443718 = [9] := by decide +kernel
example : Shear.pending 6443719 = [] := by decide +kernel
example : Shear.verdict 6443719 9 = some true := by decide +kernel
example : Shear.verdict 6443719 10 = some false := by decide +kernel
example : Claim 99 (5*(3*99-1)) := Mesh.Lip.five le_rfl
example : Claim 134 (6*(3*134-1)) := Mesh.Lip.six le_rfl
example : Claim 518 (7*(3*518-1)) := Mesh.Lip.seven le_rfl
example : Claim 462872 (8*(3*462872-1)) := Shear.eight le_rfl
example : Claim 6443719 (9*(3*6443719-1)) := Shear.nine le_rfl

end E612.Odd
