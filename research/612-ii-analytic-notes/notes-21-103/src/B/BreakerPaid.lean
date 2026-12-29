import BreakerFlow
namespace E612.Breaker
open Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem finalCut (hr : 300≤r) (g : buffered r A B 0) (e : 2*(A-B)≤19*b) :
    funded r A B b := by
  apply relay (P:=fun x L c => buffered r x L 0 ∧ 2*(x-L)≤19*c) _ _ ⟨g,e⟩
  · intro A B C D p q w k N s b t
    have :=Lake.first s
    have u:=overRoad (Lake.paid s) hr t.1
    have v:=(view (by omega : 0≤0- -k) u)
    refine Or.inr ⟨(bare _ _ _).mpr v,?_⟩
    by_cases c : 0<k
    · obtain ⟨y,z,R,u,_⟩:=s.step
      have j:=(bare _ _ _).mp t.1
      have :=travel s c (loss u.toStep s.start (by omega) hr j.2).2.1;omega
    have :=Lake.order s;omega
  intro L x y z R p q w u a i b t
  exact finishBill (d:=19) u.toStep a i (by omega)
    (fun v => ⟨t.2,(loss u.toStep a v hr ((bare _ _ _).mp t.1).2).2.1⟩) (by decide)

theorem lowBudget (hr : 300≤r) (a : sector r A B) (g : 1≤B)
    (t : Below r A B X Y h N h) (s : Window r Y X y z R p q w) (v : p+q+w≤26)
    (e : 100*(2*h-tag r A B)≤19*r-900) :
    funded r X Y (2*h-tag r A B) := by
  obtain ⟨u,i,j⟩:=atPeak hr a g t s v e
  exact finalCut hr u j
end E612.Breaker
