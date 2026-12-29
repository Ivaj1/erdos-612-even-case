import RungHigh
import RungReach
namespace E612.Rung
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem enough (s : Step r L x y z R p q w) (a : L≤x)
    (j : Crest.zone r x L) (v : p+q+w≤26) (i : 12*r≤19*b) : high r x L b := by
  have :=s.hr;have :=(gate j s.hr).2;have :=width s a j v
  exact ⟨⟨j,by omega⟩,by omega⟩

theorem full (j : Crest.zone r A B) (i : 12*r≤19*b) : funded r A B b := by
  apply relay (P:=fun x L c => Crest.zone r x L ∧ 12*r≤19*c) _ _ ⟨j,i⟩
  · intro A B C D p q w k N s b t
    have :=Lake.first s
    by_cases v : k=0
    · exact Or.inr ⟨(Crest.keep s t.1).1,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    exact Or.inl (highPay (enough u.toStep s.start t.1 (by omega) t.2))
  intro L x y z R p q w u a i b t
  have :=u.hr
  by_cases v : p+q+w≤26
  · have f:=enough u.toStep a t.1 v t.2
    simpa only [Int.mul_zero,Int.sub_zero] using highPay f _ _ _ _ _ _ _ _ _ _ _ (.stop a) u i
  exact finishBill (d:=10) u.toStep a i (by omega) (fun j=>by omega) (by decide)

def test (r x L b : Int) := high r x L b ∨ middle r x L b ∨
    (Crest.zone r x L ∧ (12*r≤19*b ∨ x-L≤5*b))

theorem paid (j : test r x L b) : funded r x L b := by
  rcases j with h|m|⟨t,i|i⟩
  · exact highPay h
  · exact midPay m
  · exact full t i
  exact Crest.finish10 t i
end E612.Rung
