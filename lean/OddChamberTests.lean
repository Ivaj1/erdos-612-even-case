import Odd.ChamberFinish
open E612.Odd

#print axioms E612.Odd.Chamber.added
#print axioms E612.Odd.Chamber.zero
#print axioms E612.Odd.Chamber.charge
#print axioms E612.Odd.Chamber.obstruction
#print axioms E612.Odd.Chamber.excludes
#print axioms E612.Odd.Chamber.reserve
#print axioms E612.Odd.Chamber.turnSpare
#print axioms E612.Odd.Chamber.triple
#print axioms E612.Odd.Chamber.frame_of_spare
#print axioms E612.Odd.Chamber.same
#print axioms E612.Odd.Chamber.same_key
#print axioms E612.Odd.Chamber.grow
#print axioms E612.Odd.Chamber.safe
#print axioms E612.Odd.Chamber.Quad.sum
#print axioms E612.Odd.Chamber.Quad.fixed
#print axioms E612.Odd.Chamber.line
#print axioms E612.Odd.Chamber.ray_cost
#print axioms E612.Odd.Chamber.cost
#print axioms E612.Odd.Chamber.polynomial
#print axioms E612.Odd.Chamber.masses
#print axioms E612.Odd.Chamber.Box.put_amount
#print axioms E612.Odd.Chamber.Box.cleared
#print axioms E612.Odd.Chamber.Box.init
#print axioms E612.Odd.Chamber.tallied
#print axioms E612.Odd.Chamber.uniform
#print axioms E612.Odd.Chamber.run9
#print axioms E612.Odd.Chamber.run8
#print axioms E612.Odd.Chamber.Chord.bound
#print axioms E612.Odd.Chamber.Chord.probe
#print axioms E612.Odd.Chamber.Chord.calc_residual
#print axioms E612.Odd.Chamber.Chord.shared9
#print axioms E612.Odd.Chamber.Chord.chord9
#print axioms E612.Odd.Chamber.Chord.normal9
#print axioms E612.Odd.Chamber.Chord.no_gap9
#print axioms E612.Odd.Chamber.Chord.shared8
#print axioms E612.Odd.Chamber.Chord.chord8
#print axioms E612.Odd.Chamber.Chord.normal8
#print axioms E612.Odd.Chamber.Chord.no_gap8
#print axioms E612.Odd.Chamber.obstructed
#print axioms E612.Odd.Chamber.pulls
#print axioms E612.Odd.Chamber.recenters
#print axioms E612.Odd.Chamber.no_planes
#print axioms E612.Odd.Chamber.scope
#print axioms E612.Odd.Chamber.all_remaining
#print axioms E612.Odd.Chamber.graph_iff
#print axioms E612.Odd.Chamber.must_split
#print axioms E612.Odd.Chamber.positive_control
#print axioms E612.Odd.Jump.price_iff_all
#print axioms E612.Odd.eventual_iff
#print axioms E612.Odd.Wide.original
#print axioms E612.Odd.Wide.exact_reduction
#print axioms E612.Odd.Wide.inventory

example : Wide.remaining 46 8 ∧ Wide.remaining 85 8 ∧ ¬Wide.remaining 86 8 ∧
    ¬Wide.remaining 45 8 := by decide +kernel

example : ¬Wide.remaining 41 9 ∧ Wide.remaining 42 9 ∧ Wide.remaining 192 9 ∧
    ¬Wide.remaining 193 9 ∧ ¬Wide.remaining 207 9 ∧ Wide.remaining 208 9 ∧
    Wide.remaining 455 9 ∧ ¬Wide.remaining 456 9 := by decide +kernel

example : Chamber.rays9.length = 332 ∧ Chamber.rays8.length = 526 :=
  by decide +kernel

example : Chamber.sample 42 9 = Chamber.rows Chamber.rays9 0 := rfl
example : Chamber.sample 46 8 = Chamber.rows Chamber.rays8 0 := rfl
example : Chamber.sample 455 9 = Chamber.rows Chamber.rays9 413 := rfl

example (P : Port.Rate) (h : Port.Good 56 42 9 P) (M : Chamber.Model) :
    ¬Chamber.matchesOn 42 9 (Chamber.sample 42 9) (Chamber.pull 56 42 9 P) M :=
  Chamber.obstructed (.inr ⟨rfl,le_rfl⟩) (Chamber.pulls (by decide) h) M

example (M : Chamber.Model) : ¬Port.Good 85 46 8 (Chamber.value 85 8 M) :=
  Chamber.all_remaining (by decide) (by decide) M

example (M : Chamber.Model) : ¬Port.Good 455 455 9 (Chamber.value 455 9 M) :=
  Chamber.all_remaining (by decide) le_rfl M

example (M : Chamber.Model) : ¬Port.Good 1000000 1000000 9 (Chamber.value 1000000 9 M) :=
  Chamber.no_planes (.inr ⟨rfl,by decide⟩) le_rfl M

example (M : Chamber.Model) : Eventual 193 5202 ∧ ¬Port.Good 193 193 9 (Chamber.value 193 9 M) :=
  ⟨(Wide.through207 (t:=9) (by decide) (by decide) (by decide) (by decide)).mpr le_rfl,
    Chamber.positive_control.2 M⟩
