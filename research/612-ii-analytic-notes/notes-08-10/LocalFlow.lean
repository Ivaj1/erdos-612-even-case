import Physical
/-! Physical carry through both interrupted and uninterrupted chains. -/
namespace E612.Discharge
open HalfCore
open scoped Classical
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {r d M : Int} {a u b g v W : Seq} {i j k n : Nat}

theorem potNN (s : Account r d M a u b g v W) (j : Nat) : 0≤pot u b j := by
  have := s.hu (j+2)
  unfold pot
  split <;> omega

theorem duesBounds (s : Account r d M a u b g v W) (j : Nat) :
    0≤dues u b j ∧ dues u b j≤2*u (j+3) := by
  have := s.hu (j+3)
  unfold dues
  split <;> omega

theorem oneSupply (s : Account r d M a u b g v W) (j : Nat) :
    dues u b j≤pot u b j+pot u b (j+2) := by
  by_cases f : ordinary b u j
  · obtain ⟨i,l,m,hl,e,p,q⟩ := subpath s (j:=j) (k:=1) (by omega)
      (fun z h => by rw [show j+2*z=j by omega]; exact f)
    have y := halves e (i:=l) (n:=1) hl
    have x := p 0 (by omega); have a := q 0 (by omega); have b := q 1 (by omega)
    simp only [gain,Nat.add_zero,Nat.reduceMul] at x a b y
    omega
  rw [show dues u b j=0 from ite_eq_right f]
  have := potNN s j; have := potNN s (j+2)
  omega

theorem twoSupply (s : Account r d M a u b g v W) (j : Nat) :
    dues u b j+dues u b (j+2) ≤ pot u b j+pot u b (j+2)+pot u b (j+4) := by
  by_cases f : ordinary b u j
  · by_cases g : ordinary b u (j+2)
    · obtain ⟨i,l,m,hl,e,p,q⟩ := subpath s (j:=j) (k:=2) (by omega) (by
        intro z h; rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;> assumption)
      have y := halves e (i:=l) (n:=2) hl
      have x := p 0 (by omega); have x' := p 1 (by omega)
      have a := q 0 (by omega); have b := q 1 (by omega); have c := q 2 (by omega)
      simp only [gain,Nat.add_zero,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] at x x' a b c y
      omega
    rw [show dues u b (j+2)=0 from ite_eq_right g]
    have := oneSupply s j; have := potNN s (j+4)
    omega
  rw [show dues u b j=0 from ite_eq_right f]
  have t := oneSupply s (j+2); rw [show j+2+2=j+4 by omega] at t
  have := potNN s j
  omega

noncomputable def excess (u b : Seq) (j : Nat) := dues u b j-pot u b j
noncomputable def flow (u b : Seq) (j : Nat) :=
  max 0 (max (excess u b (j+2)) (excess u b j+excess u b (j+2)))

theorem fits (s : Account r d M a u b g v W) (j : Nat) :
    0≤flow u b j ∧ flow u b j≤pot u b (j+4) ∧ flow u b j≤dues u b (j+2) := by
  have := twoSupply s j
  have := oneSupply s j
  have t := oneSupply s (j+2); rw [show j+2+2=j+4 by omega] at t
  have := potNN s (j+2); have := potNN s (j+4); have := duesBounds s (j+2)
  unfold flow excess
  omega

theorem recurrence (s : Account r d M a u b g v W) (j : Nat) :
    flow u b (j+2)=max 0 (flow u b j + excess u b (j+4)) := by
  suffices cond : excess u b j≤0 ∨ excess u b j+excess u b (j+2)≤0 ∨
      excess u b j+excess u b (j+2)+excess u b (j+4)≤0 by
    unfold flow
    rw [show j+2+2=j+4 by omega]
    omega
  unfold excess
  by_cases f : ordinary b u j
  · by_cases g : ordinary b u (j+2)
    · by_cases t : ordinary b u (j+4)
      · obtain ⟨i,l,m,hl,e,p,q⟩ := subpath s (j:=j) (k:=3) (by omega) (by
          intro z h
          rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl <;> assumption)
        have y := shortAll e (i:=l) hl
        have x := p 0 (by omega); have x' := p 1 (by omega); have x'' := p 2 (by omega)
        have a := q 0 (by omega); have b := q 1 (by omega); have c := q 2 (by omega)
        unfold Short at y
        simp only [Nat.add_zero,Nat.reduceMul] at x x' x'' a b c
        omega
      rw [show dues u b (j+4)=0 from ite_eq_right t]
      have := twoSupply s j; omega
    rw [show dues u b (j+2)=0 from ite_eq_right g]
    have := oneSupply s j; omega
  rw [show dues u b j=0 from ite_eq_right f]
  have := potNN s j; omega
end E612.Discharge
