import CrestPay
namespace E612.Crest
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem bound (s : Step r L x y z R p q w) (v : p+q+w≤26) (a : L≤x)
    (g : zone r x L) (k : 2*q-p-w<19*(27-p-q-w)) :
    H r x L ≤ 9084*r-13824 := by
  have t:=(fast s v a g).2 k
  have :=s.hr;have :=s.hp;have :=s.hw;have :=s.left;have :=limits r x L
  obtain ⟨_,_,_,_,u⟩:=upperClip s v
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · have :=u 1 1 12 2 (by omega) (by omega) (by omega) (by omega);omega
  · have :=u 1 1 10 5 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases j : p≤4
    · have :=u 1 0 4 7 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 2 13 7 (by omega) (by omega) (by omega) (by omega);omega
  · have :=u 1 1 8 9 (by omega) (by omega) (by omega) (by omega);omega
  · have :=u 1 1 7 11 (by omega) (by omega) (by omega) (by omega);omega
  · have :=u 1 1 6 13 (by omega) (by omega) (by omega) (by omega);omega

def bright (r x L : Int) := zone r x L ∧ 9084*r-13824<H r x L
theorem rush (s : Step r L x y z R p q w) (v : p+q+w≤26) (a : L≤x)
    (g : bright r x L) : 19*(27-p-q-w)≤2*q-p-w := by
  by_cases k : 2*q-p-w<19*(27-p-q-w)
  · have :=bound s v a g.1 k;have :=g.2;omega
  omega

theorem top (g : bright r A B) (h : 2*(A-B)≤19*b) : funded r A B b := by
  apply relay (P:=fun x L c => bright r x L ∧ 2*(x-L)≤19*c) _ _ ⟨g,h⟩
  · intro A B C D p q w k N s b t
    have :=Lake.first s
    obtain ⟨j,l⟩:=keep s t.1.1
    have e:=t.1.2
    refine Or.inr ⟨⟨j,by omega⟩,?_⟩
    by_cases v : k=0
    · have :=Lake.order s;omega
    obtain ⟨y,z,R,u,_⟩:=s.step
    have :=Sea.travel s (by omega) (rush u.toStep (by omega) s.start t.1);omega
  intro L x y z R p q w u a i b t
  exact finishBill (d:=19) u.toStep a i (by omega) (fun v => ⟨t.2,rush u.toStep v a t.1⟩) (by decide)
end E612.Crest
