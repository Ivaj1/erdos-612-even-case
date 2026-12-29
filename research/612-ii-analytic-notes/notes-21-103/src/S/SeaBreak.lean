import SeaWitness
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


set_option maxRecDepth 10000

theorem badFlow : Flow 32 177 32 80 80 (38/5) := by
  have t : Flow 32 177 32 129 (184/5) 0 :=
    .free (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a : Arc 32 129 (184/5) 120 (217/5) (3/5) 6 17 2 := by
    refine ⟨⟨by decide,by decide,by decide,by decide⟩,?_,?_,?_,?_,?_,?_⟩
    all_goals try unfold left
    all_goals decide +kernel
  have b : Arc 32 120 (217/5) (496/5) (297/5) (8/5) 6 16 3 := by
    refine ⟨⟨by decide,by decide,by decide,by decide⟩,?_,?_,?_,?_,?_,?_⟩
    all_goals try unfold left
    all_goals decide +kernel
  have c : Arc 32 (496/5) (297/5) 80 77 (8/5) 5 16 4 := by
    refine ⟨⟨by decide,by decide,by decide,by decide⟩,?_,?_,?_,?_,?_,?_⟩
    all_goals try unfold left
    all_goals decide +kernel
  exact flowCast (stopAt (.join t (.join (.take a) (.join (.take b) (.take c))))) (by decide +kernel)

theorem fails30 : ¬allEntries 30 := by
  intro b
  have v : Flow (level 30) (reduc 180) (reduc 35) 80 80 (38/5) := by
    rw [show level 30=32 by unfold level;decide +kernel,
      show reduc 180=177 by unfold reduc;decide +kernel,show reduc 35=32 by unfold reduc;decide +kernel]
    exact badFlow
  have d:=b 374 27 (by decide) (by decide) (by unfold sector;decide)
    _ _ _ _ _ _ _ _ _ _ _ _ reached30.1 reached30.2 (by decide) v
  rw [tag30] at d
  exact (by decide +kernel : ¬ 2*(38/5:Rat)≤((2*11-7:Int):Rat)) d

theorem openGap : ¬boundary 30 := fun h => fails30 (sufficient h)
end E612.Sea
