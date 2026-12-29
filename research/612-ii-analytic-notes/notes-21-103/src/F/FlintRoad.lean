import FlintDoor
namespace E612.Flint
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem covered (s : Below r A B C D M N h) (a : 2*(A+h)≤17*r) (b : 1≤D) :
    Road r (band r) A B C D M N := by
  induction s with
  | stop v e => exact .stop ⟨v,by omega⟩
  | move v e t s ih =>
    have :=t.hL;have :=book t.toStep v e (by have :=(roof s).1;omega)
    exact .move ⟨v,by omega⟩ t (ih (by omega) b)

def arrival (r A B M N b : Int) := ∃ x L u n, openKey r x L (b+2*(M-u)) ∧
    Road r (band r) x L A B u n

theorem cut (hr : 10000≤r) (s : Below r A B C D M N h) (a : h≤r) (t : rich r A B b)
    (j : band r C D) (u : 1≤D) :
    Road r (band r) A B C D M N ∨ arrival r C D M N b := by
  induction s generalizing b with
  | stop => exact Or.inl (.stop j)
  | @move L x y z R p q w C D M N h i k g s ih =>
    by_cases v : p+q+w≤26
    · have :=(Bank.size g.toStep v).2.2.1
      exact Or.inl (covered (.move i k g s) (by omega) u)
    have l:=keep t i g (by omega) hr
    rcases ih (by omega) l j u with f|f
    · by_cases d : 2*(x-L)≤17*r
      · exact Or.inl (.move ⟨i,d⟩ g f)
      have :=deliver t (by omega) g (by omega) hr (Bank.ends f).1
      right;refine ⟨_,_,_,_,?_,f⟩
      rw [show p+q+w-27+M-M=p+q+w-27 by omega]
      exact this
    obtain ⟨x₀,L₀,v₀,n₀,h₀,r₀⟩:=f
    right;refine ⟨_,_,_,_,?_,r₀⟩
    rw [show b+2*(p+q+w-27+M-v₀)=b+2*(p+q+w-27)+2*(M-v₀) by omega]
    exact h₀
end E612.Flint
