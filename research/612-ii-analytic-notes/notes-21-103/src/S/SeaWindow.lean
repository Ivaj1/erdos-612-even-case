import SeaToll
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

theorem countArc (s : Arc ρ ξ η α β τ p q w) (r0 : 0<ρ)
    (u : 6*ρ≤α) (v : β≤ρ) :
    ∃ i j l o, Times ρ ξ η α β ((27-(p:Rat)-q-w)*τ) i j l o := by
  have t:=s.time
  have x:=s.down;have y:=s.up;have d:=s.finish;unfold left at d
  by_cases e : τ=0
  · rw [e,Rat.mul_zero]
    exact ⟨_,_,_,_,noCost (by grind) (by grind)⟩
  obtain ⟨h0,h1,rfl,rfl⟩:=directions s r0 u v (by grind)
  have f : q=15 ∨ q=16 ∨ q=17 ∨ q=18 := by omega
  rcases f with rfl|rfl|rfl|rfl
  · refine ⟨τ,0,0,0,by grind,by grind,by grind,by grind,?_,?_,?_,?_⟩
    · unfold level15;apply exactBill <;> grind
    · unfold level16;apply exactBill <;> grind
    · unfold level17;apply exactBill <;> grind
    · unfold level18;apply exactBill <;> grind
  · refine ⟨0,τ,0,0,by grind,by grind,by grind,by grind,?_,?_,?_,?_⟩
    · unfold level15;simp only [Rat.mul_zero];apply blank;grind
    · unfold level16;apply exactBill <;> grind
    · unfold level17;apply exactBill <;> grind
    · unfold level18;apply exactBill <;> grind
  · refine ⟨0,0,τ,0,by grind,by grind,by grind,by grind,?_,?_,?_,?_⟩
    · unfold level15;simp only [Rat.mul_zero];apply blank;grind
    · unfold level16;simp only [Rat.mul_zero, Rat.add_zero];apply blank;grind
    · unfold level17;apply exactBill <;> grind
    · unfold level18;apply exactBill <;> grind
  · refine ⟨0,0,0,τ,by grind,by grind,by grind,by grind,?_,?_,?_,?_⟩
    · unfold level15;simp only [Rat.mul_zero];apply blank;grind
    · unfold level16;simp only [Rat.mul_zero, Rat.add_zero];apply blank;grind
    · unfold level17;simp only [Rat.mul_zero, Rat.add_zero];apply blank;grind
    · unfold level18;apply exactBill <;> grind
theorem count (s : Flow ρ ξ η α β κ) (r0 : 0<ρ) (u : 6*ρ≤α) (v : β≤ρ) :
    ∃ i j l o, Times ρ ξ η α β κ i j l o := by
  induction s with
  | free a b => exact ⟨_,_,_,_,noCost a b⟩
  | take a => exact countArc a r0 u v
  | join a b ih jh =>
    have :=envelope a;have :=envelope b
    obtain ⟨_,_,_,_,a0⟩:=ih (by grind) (by grind)
    obtain ⟨_,_,_,_,b0⟩:=jh u v
    exact ⟨_,_,_,_,together a0 b0⟩
end E612.Sea
