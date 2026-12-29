import SeaRule
import CrestTurn
namespace E612.Crest
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem finish10 (g : zone r A B) (h : A-B≤5*b) : funded r A B b := by
  apply relay (P:=fun x L c => zone r x L ∧ x-L≤5*c) _ _ ⟨g,h⟩
  · intro A B C D p q w k N s b t
    refine Or.inr ⟨(keep s t.1).1,?_⟩
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s;omega
    obtain ⟨y,z,R,u,_⟩:=s.step
    have :=Sea.travel s (by omega) (fast u.toStep (by omega) s.start t.1).1;omega
  intro L x y z R p q w u a i b t
  exact finishBill (d:=10) u.toStep a i (by omega) (fun v => ⟨by omega,(fast u.toStep v a t.1).1⟩) (by decide)

def start (r x L b M : Int) :=
  zone r x L ∧ (M=30 ∨ (M=25 ∧ 8640*r≤H r x L)) ∧ 2*(x-L)≤19*b ∧
  25956*r+1728*M*(r-1)+7392*(x-L)≤7*H r x L+77280*b

theorem slow (u : Step r L x y z R p q w) (a : L≤x) (v : p+q+w≤26)
    (t : start r x L b M) (l : 2*q-p-w<19*(27-p-q-w)) : x-L≤5*b := by
  obtain ⟨j,h,g,f⟩:=t
  have :=limits r x L
  rcases h with rfl|⟨rfl,e⟩
  · have :=lower u v a j l;omega
  have :=higher u v a j e l;omega

theorem continueStage (t : start r A B b M) (s : Stage r A B C D p q w k N)
    (v : 19*k≤(A-B)-(C-D)) : start r C D (b-2*k) M := by
  have :=s.debit
  obtain ⟨j,l⟩:=keep s t.1
  obtain ⟨_,i,h,f⟩:=t
  exact ⟨j,by omega,by omega,by omega⟩

theorem transport (t : start r A B b M) : funded r A B b := by
  apply relay (P:=fun x L c => start r x L c M) _ _ t
  · intro A B C D p q w k N s b t
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s;exact Or.inr (continueStage t s (by omega))
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases l : 19*(27-p-q-w)≤2*q-p-w
    · exact Or.inr (continueStage t s (Sea.travel s (by omega) l))
    exact Or.inl (finish10 t.1 (slow u.toStep s.start (by omega) t (by omega)))
  intro L x y z R p q w u a i b t
  have h:=t.2.2.1
  by_cases v : p+q+w≤26 ∧ 2*q-p-w<19*(27-p-q-w)
  · have f:=slow u.toStep a v.1 t v.2
    exact finishBill (d:=10) u.toStep a i (by omega) (fun j => ⟨by omega,(fast u.toStep j a t.1).1⟩) (by decide)
  exact finishBill (d:=19) u.toStep a i (by omega) (fun j => ⟨h,by omega⟩) (by decide)
end E612.Crest
