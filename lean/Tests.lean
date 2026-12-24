import Classification

/-! Run with `lake env lean Tests.lean` after the default build. -/
open E612

-- Direct uses of both directions of the degree theorem.
example : EvenConjAt 10 288 :=
  (erdos612_even_classification 10 288 (by decide) (by decide) (by decide)).mpr (by decide)
example : ¬ EvenConjAt 2 16 := by
  rw [erdos612_even_classification 2 16 (by decide) (by decide) (by decide)]
  decide
example : ¬ EPPTAt 11 350 := by
  rw [erdos612_eppt_classification 11 350 (by decide) (by decide) (by decide)]
  decide

-- A malformed grid, an inflated clique hint, and a missing potential must
-- each fail a kernel comparison. u = 1 is active for this small instance.
example : ({table3_1 with xyz := fun _ => 0} : Table).grid = false := by decide +kernel
example : ({table3_1 with hint := fun _ _ => Words.ones table3_1.N * 31} : Table).entry 0 1 =
    false := by decide +kernel
example : ({table3_1 with cost := fun _ _ => 0} : Table).row 0 1 = false := by decide +kernel

#print axioms E612.Table.sharp
#print axioms E612.eppt_iff_even
#print axioms E612.erdos612_even_false_all
#print axioms E612.erdos612_even_iff
#print axioms E612.erdos612_even_classification
#print axioms E612.erdos612_eppt_classification

#print E612.EvenConjAt
#print E612.EPPTAt
#print E612.SharpAt
#check E612.erdos612_even_true
#check E612.erdos612_even_iff
#check E612.erdos612_even_classification
#check E612.erdos612_eppt_classification

-- Audit the finite checks separately from the graph-theoretic result.
#print axioms E612.checked3_1
#print axioms E612.checked3_2
#print axioms E612.checked4_1
#print axioms E612.checked4_2
#print axioms E612.checked5_1
#print axioms E612.checked5_2
#print axioms E612.checked6_1
#print axioms E612.checked7_1
#print axioms E612.checked8_1
#print axioms E612.checked9_1
#print axioms E612.checked10_1
#print axioms E612.Table.transition
#print axioms E612.Words.flag_ge
