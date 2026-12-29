import SeaRule
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def middle (r x L b : Int) := wide r x L ∧ 2*(x-L)≤10*b ∧ 350*r-920≤28*(x+4*L)+105*b

theorem growth (s : Stage r A B C D p q w k N) (t : 0<k) (j : wide r A B) :
    15*k≤2*(C+4*D-(A+4*B)) := by
  obtain ⟨y,z,R,u,_⟩:=s.step
  have :=Lake.first s
  have :=Int.mul_le_mul_of_nonneg_left (cheap u.toStep (by omega) s.start j) s.debit
  have :=(limit4 s j.1 j.2.1).2
  apply Int.le_of_mul_le_mul_left _ (by omega : 0<27-p-q-w)
  grind

theorem midPay (h : middle r A B b) : funded r A B b := by
  apply relay (P:=middle r) _ _ h
  · intro A B C D p q w k N s b t
    obtain ⟨j,l,e⟩:=t
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s
      have :=(limit4 s j.1 j.2.1).1
      exact Or.inr ⟨wideStep s j,by omega,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases c : 10*(27-p-q-w)≤2*q-p-w
    · have :=travel s (by omega) c
      have :=growth s (by omega) j
      exact Or.inr ⟨wideStep s j,by omega,by omega⟩
    have :=surge u.toStep (by omega) s.start j (by omega)
    exact Or.inl (widePay j (by omega))
  intro L x y z R p q w u a i b t
  obtain ⟨j,l,e⟩:=t
  by_cases v : p+q+w≤26 ∧ 2*q-p-w<10*(27-p-q-w)
  · have :=surge u.toStep v.1 a j v.2
    exact finishBill (d:=7) u.toStep a i (by omega) (fun d => ⟨by omega,seven u.toStep d a j⟩) (by decide)
  exact finishBill (d:=10) u.toStep a i (by omega) (fun d => ⟨l,by omega⟩) (by decide)
end E612.Sea
