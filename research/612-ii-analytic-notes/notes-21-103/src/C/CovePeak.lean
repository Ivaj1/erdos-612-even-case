import CoveLate
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def target (r x L b : Int) :=
  live r x L 0 ∧ 200*(x-L)+441*r+360≤1900*b ∧
  14*(703*r-1900)≤50*score r x L+3850*b

theorem lowPay (hr : 16≤r) (g : 2*A≤13*r) (u : target r A B b) : funded r A B b := by
  obtain ⟨i,f,d⟩:=u
  obtain ⟨j,l⟩:=plain hr g (L:=B) (by have :=facts (by omega) i;omega)
  exact highPay ⟨j,f,by omega⟩

theorem cover (u : target r A B b) : funded r A B b := by
  apply relay (P:=target r) _ _ u
  · intro A B C D p q w k N s b t
    have :=Lake.first s
    by_cases v : 2*A≤13*r
    · exact Or.inl (lowPay (by omega) v t)
    obtain ⟨i,f,d⟩:=t
    obtain ⟨j,l,e⟩:=passHigh s i (by omega)
    exact Or.inr ⟨j,by omega,by omega⟩
  intro L x y z R p q w u a i b t
  have hr:=u.hr
  by_cases v : 2*x≤13*r
  · have :=lowPay hr v t _ _ _ _ _ _ _ _ _ _ _ (.stop a) u i
    simpa using this
  have :=t.2.1
  exact finishBill (d:=19) u.toStep a i (by omega)
    (fun d => ⟨by omega,(upperSpeed u.toStep a t.1 (by omega) (by omega) d).1⟩) (by decide)
end E612.Cove
