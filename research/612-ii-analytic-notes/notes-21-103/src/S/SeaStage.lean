import SeaProportion
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

theorem stage (s : Stage r A B C D p q w k N) :
    Flow (level r) (reduc A) (reduc B) (reduc C) (reduc D) k := by
  have t:=Lake.first s
  have e : reduc D≤reduc C := by
    have :=Rat.intCast_le_intCast.mpr (by omega : D≤C)
    unfold reduc;grind
  by_cases a : k=0
  · have :=Lake.order s
    rw [a, Rat.intCast_zero]
    have :=Rat.intCast_le_intCast.mpr (by omega : C≤A)
    have :=Rat.intCast_le_intCast.mpr (by omega : A-C≤10*(D-B))
    exact .free (by unfold reduc;grind) (by unfold reduc;grind) e
  obtain ⟨τ,i,j,h,e1,e2,e3⟩:=fractionBound s (by omega)
  obtain ⟨y,z,R,u,_⟩:=s.step
  have g : Kind p q w:=⟨by omega,by omega,by omega,by omega⟩
  let ξ:=reduc A-((q:Rat)-w)*τ
  let η:=reduc B+((q:Rat)-p)*τ
  have x : reduc C≤ξ := by unfold ξ reduc;grind
  have l : η≤reduc D := by unfold η reduc;grind
  have d0 : η≤ξ := by grind
  have ff:=subArc u.toStep g i j (ξ:=ξ) (η:=η) rfl rfl d0
  have d1 : ξ-reduc C≤10*(reduc D-η) := by unfold ξ η reduc;grind
  exact flowCast (.join (.take ff) (.free x d1 e)) (by grind)

theorem allStages {o : Nat} (s : Descent r A B C D k N o) :
    Flow (level r) (reduc A) (reduc B) (reduc C) (reduc D) k := by
  induction s with
  | stop a =>
    have :=Rat.intCast_le_intCast.mpr a
    rw [Rat.intCast_zero]
    exact .free (by grind) (by grind) (by unfold reduc;grind)
  | move a b ih =>
    exact flowCast (.join (stage a) ih) (by grind)
end E612.Sea
