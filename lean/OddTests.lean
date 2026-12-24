import OddClassification

/-! Test the public statements and both sides of every reported transition. -/
namespace E612.Odd

#print Claim
#check @eppt_ii
#check @sharp_iff
#check @cycle_iff

#check @original

example : Claim 2 5000 := (eppt_ii (by decide) (by decide) (by decide)).mpr (by decide +kernel)
example : Claim 3 168 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 3 176 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 4 176 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 4 187 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 5 196 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 5 210 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 6 238 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 6 255 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 7 260 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 7 280 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 8 253 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 8 276 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 9 260 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 9 286 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 9 312 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 10 261 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 10 290 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 10 319 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 10 348 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 11 288 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 11 320 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 11 352 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 11 384 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 12 350 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : Claim 12 385 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬Claim 12 420 := by
  rw [eppt_ii (by decide) (by decide) (by decide)]
  decide +kernel
example : ¬ Claim 3 800 := K7.false_from_22 100 (by decide)
example : Claim 4096 (2*(3*4096-1)) := small (by decide) (by decide) (by decide)
example : ¬ Claim 17010 (153*(3*17010-1)) := Uniform.asymptotic (by decide) (by decide)
example : ¬ Claim 82 (419*(3*82-1)) := uniform_false (by decide) (by decide)
example : ¬ Claim 33480 (201*(3*33480-1)) := eventual _ _ (by decide) (by decide)
example : ¬ Claim 13 (150*(3*13-1)) := by
  rw [odd_iff (by decide) (by decide)]
  decide +kernel

/-- These two cycles exercise the iterative fallback itself. The first
needs a nonzero potential. The second violates the bound on repetition. -/
example : Relax.evaluate (fun x y : Fin 2 => x ≠ y)
    (fun x => 2*x.val) 1 2 = true := by decide +kernel
example : Relax.evaluate (fun x y : Fin 2 => x ≠ y)
    (fun x => x.val) 1 2 = false := by decide +kernel
set_option maxHeartbeats 3000000 in
example : inventory 13 = (List.range 111).map (·+3) := by decide +kernel
example : trueMultipliers 10 = [1,2,3,4,5,6,7,8,9,11] := by decide +kernel
example : trueMultipliers 11 = [1,2,3,4,5,6,7,8,9,11] := by decide +kernel
example : 3 ∈ inventory 13 := mem_inventory.mpr (by decide +kernel)
example : 114 ∉ inventory 13 := by rw [mem_inventory]; decide +kernel
example : answer 13 3 = relax 13 3 := inventory_answer (r:=13) (t:=3) (mem_inventory.mpr (by decide +kernel))
/-- A link failing the degree and a link creating a triangle. -/
private def singletonLayer : State 2 2 := blank {0} 0
private def edgeLayer : State 2 2 := (Finset.univ, fun i j => decide (i ≠ j), fun _ => 0)
example : ¬Link 2 singletonLayer singletonLayer (allEdges 2) := by decide +kernel
example : ¬Link 2 singletonLayer edgeLayer (allEdges 2) := by decide +kernel
example : Link 3 singletonLayer edgeLayer (allEdges 2) := by decide +kernel

#print axioms original
#print axioms eppt_ii
#print axioms sharp_iff
#print axioms Relax.evaluate_iff
#print axioms relax_iff
#print axioms rank_list
#print axioms classification
#print axioms cycle_iff
#print axioms uniform_false
#print axioms window
#print axioms Uniform.asymptotic
#print axioms eventual
#print axioms k7_iff
#print axioms k9_iff
#print axioms k11_iff
#print axioms k13_iff
#print axioms k15_iff
#print axioms k17_iff
#print axioms k19_iff
#print axioms k21_iff
#print axioms k23_iff
#print axioms k25_iff
#print axioms switches
end E612.Odd
