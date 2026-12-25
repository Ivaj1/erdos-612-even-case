import OddCatalog

open E612.Odd

#print axioms Table.Band.required
#print axioms Table.Band.via_table
#print axioms checked30_6
#print axioms checked28_7
#print axioms Catalog.six
#print axioms Catalog.seven
#print axioms Catalog.step
#print axioms Catalog.graph
#print axioms Link.coupled_slide
#print axioms Link.border
#print axioms Link.line
#print axioms Link.cost
#print axioms Link.step
#print axioms Link.no_deficit
#print axioms Link.verified
#print axioms Link.linked
#print axioms Link.graph
#print axioms Link.safe8
#print axioms Link.safe9
#print axioms Link.paid8
#print axioms Link.paid9
#print axioms Link.from8
#print axioms Link.from9
#print axioms Catalog.encode
#print axioms Catalog.decode_ok
#print axioms Catalog.nested
#print axioms Catalog.before
#print axioms Catalog.explicit_iff
#print axioms Catalog.conditional_iff
#print axioms Catalog.kernel_remaining
#print axioms Catalog.unknown_count
#print axioms Catalog.evaluated_count
#print axioms Catalog.original
#print axioms Catalog.with_certificate
#print axioms Catalog.asymptotic

example : Claim 19 336 := Catalog.six (by decide) (by decide)
example : Claim 30 534 := Catalog.six (by decide) (by decide)
example : Claim 19 392 := Catalog.seven (by decide) (by decide)
example : Claim 22 455 := Catalog.seven (by decide) (by decide)
example : ¬Catalog.waiting 22 7 := by decide +kernel
example : Catalog.waiting 23 7 := by decide +kernel
example : Catalog.waiting 31 6 := by decide +kernel
example : ¬Catalog.waiting 81 6 := by decide +kernel
example : Catalog.decode 0 = (19,6) := by decide +kernel
example : Catalog.decode 61 = (80,6) := by decide +kernel
example : Catalog.decode 62 = (19,7) := by decide +kernel
example : Catalog.decode 321 = (278,7) := by decide +kernel
example : Catalog.decode 322 = (19,8) := by decide +kernel
example : Catalog.decode 463174 = (462871,8) := by decide +kernel
example : Catalog.decode 463175 = (19,9) := by decide +kernel
example : Catalog.decode 6906874 = (6443718,9) := by decide +kernel
example : ¬Catalog.unknown 96 8 := by decide +kernel
example : Catalog.unknown 97 8 := by decide +kernel
example : Catalog.unknown 25254 8 := by decide +kernel
example : ¬Catalog.unknown 25255 8 := by decide +kernel
example : ¬Catalog.unknown 96 9 := by decide +kernel
example : Catalog.unknown 97 9 := by decide +kernel
example : Catalog.unknown 227877 9 := by decide +kernel
example : ¬Catalog.unknown 227878 9 := by decide +kernel
example : ¬Catalog.unknown 278 7 := by decide +kernel
example : ¬Catalog.unknown 80 6 := by decide +kernel
