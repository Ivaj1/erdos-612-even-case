import OrielTotal
import FernCycle
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

open HalfCore
variable {aa uu : HalfCore.Seq} {n : Nat}

theorem mixed (hr : 320≤r) (g : Ivy.Input r 9 n aa uu)
    (bad : total aa 0 n<9*r*n) :
    (∃ i, 2*(aa i+aa (i+1))<27*r-9 ∧ 2*(aa (i+3)+aa (i+4))<27*r-9 ∧
      (aa i≤r-6 ∨ aa (i+1)≤r-6 ∨ aa (i+3)≤r-6 ∨ aa (i+4)≤r-6)) ∧
    (∃ j, ∀ k, j≤k → k<j+3*((r+24)/64).toNat → r-5≤aa k) ∧
    (∀ j, 1≤j → ¬Fern.clearLane r aa j n) := by
  refine ⟨?_,Fern.desert (by omega) g bad,?_⟩
  · apply Classical.byContradiction
    intro b
    have v : openSide r aa := by
      intro i s e
      unfold Harbor.mark Harbor.lit at s e
      simp only [Nat.add_assoc,Nat.reduceAdd] at e
      have z : ¬(aa i≤r-6 ∨ aa (i+1)≤r-6 ∨ aa (i+3)≤r-6 ∨ aa (i+4)≤r-6) :=
        fun h=>b ⟨i,by omega,by omega,h⟩
      omega
    exact Int.not_lt_of_ge (nine hr g.len g.width g.delta
      (fun i=>(g.size i).1) g.pos g.rule g.contacts v) bad
  · intro j h u
    exact Int.not_lt_of_ge (Fern.repeated (by omega) g j h u) bad
end E612.Oriel
