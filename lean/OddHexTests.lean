import OddHex

namespace E612.Odd
#print Claim
#print Eventual
#print Progress.rule
#print Hex.waiting
#print Hex.stop
#print Hex.Pairs
#print Hex.Scan.Certificate
#print Hex.Mix.common
#check Hex.original
#check Hex.explicit_original
#check Hex.explicit_eventual
#check Hex.sharp
#check Hex.large_iff
#check Hex.remaining_iff
#check Hex.residual
#check Hex.gain
#check Hex.solved_count
#check Hex.pending_count
#check Hex.Limits.rank8
#check Hex.Limits.rank9
#check Hex.Mix.mix8
#check Hex.Mix.mix9
#check Hex.Scan.sound
#check Hex.Sector.monotone_labels
#print axioms Hex.original
#print axioms Hex.explicit_original
#print axioms Hex.explicit_eventual
#print axioms Hex.sharp
#print axioms Hex.residual
#print axioms Hex.remaining_iff
#print axioms Hex.large_iff
#print axioms Hex.explicit_iff
#print axioms Hex.verdict_some
#print axioms Hex.verdict_none
#print axioms Hex.gain
#print axioms Hex.pending_count
#print axioms Hex.solved_count
#print axioms Hex.eight
#print axioms Hex.nine
#print axioms Hex.seventeen
#print axioms rank17_5
#print axioms rank17_6
#print axioms rank17_7
#print axioms rank17_8
#print axioms rank17_9
#print axioms Hex.Limits.rank8
#print axioms Hex.Limits.rank9
#print axioms Hex.Mix.mix8
#print axioms Hex.Mix.mix9
#print axioms Hex.Scan.sound
#print axioms Hex.debt_slide
#print axioms Hex.point
#print axioms Hex.line
#print axioms Hex.step
#print axioms Hex.no_deficit
#print axioms Hex.relax
#print axioms Hex.Sector.rotate
#print axioms Hex.Sector.reflect
#print axioms Hex.Sector.sector
#print axioms Hex.Sector.cycled_slopes
#print axioms Hex.Sector.reflected_slopes
#print axioms Hex.Sector.reverse
#print axioms Hex.Sector.monotone_labels
#print axioms Hex.Sector.tangent
#print axioms Hex.Sector.pole
#print axioms Hex.Sector.jump

example : Hex.verdict 10 10 = some false := by decide +kernel
example : Hex.verdict 10 11 = some true := by decide +kernel
example : Hex.verdict 11 10 = some false := by decide +kernel
example : Hex.verdict 11 11 = some true := by decide +kernel
example : Hex.verdict 15 11 = some true := by decide +kernel
example : Hex.verdict 16 11 = some false := by decide +kernel
example : Hex.pending 17 = [] := by decide +kernel
example : Hex.verdict 17 9 = some true := by decide +kernel
example : Hex.verdict 17 10 = some false := by decide +kernel
example : Hex.pending 18 = [5,6,7,8,9] := by decide +kernel
example : Hex.pending 127 = [5,6,7,8,9] := by decide +kernel
example : Hex.pending 128 = [6,7,8,9] := by decide +kernel
example : Hex.pending 139 = [6,7,8,9] := by decide +kernel
example : Hex.pending 140 = [7,8,9] := by decide +kernel
example : Hex.pending 756 = [7,8,9] := by decide +kernel
example : Hex.pending 757 = [8,9] := by decide +kernel
example : Hex.pending 633136 = [8,9] := by decide +kernel
example : Hex.pending 633137 = [9] := by decide +kernel
example : Hex.pending 8424352 = [9] := by decide +kernel
example : Hex.pending 8424353 = [] := by decide +kernel
example : Hex.verdict 8424353 9 = some true := by decide +kernel
example : Hex.verdict 8424353 10 = some false := by decide +kernel
example : Claim 17 450 := rank17_9
example : Claim 633137 (8*(3*633137-1)) := Hex.eight le_rfl
example : Claim 8424353 (9*(3*8424353-1)) := Hex.nine le_rfl

end E612.Odd
