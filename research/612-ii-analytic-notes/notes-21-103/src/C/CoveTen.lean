import CoveStage
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem surge (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : Sea.wide r x L) (v : 2*q-p-w<10*(27-p-q-w)) :
    14*(x+4*L)+18*(x-L)≤175*r-460 := by
  obtain ⟨_,_,a,b,u⟩:=upperClip s g
  have t:=s.left;have hr:=s.hr;have hp:=s.hp;have hw:=two s g j.1
  have d:=(lowTotal s (by omega)).1
  have f : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|f
  · have :=u 1 1 11 3 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 9 6 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 8 8 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 7 10 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 5 13 (by decide) (by decide) (by omega) (by omega);omega
  have :=(capR s g).1
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p+w≤4) (by omega : 0≤r)
  omega

def ten (r x L b : Int) := door r x L ∧ 2*(x-L)≤10*b ∧ 175*r-460≤14*(x+4*L)+63*b

theorem turn (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : ten r x L b) (v : 2*q-p-w<10*(27-p-q-w)) : funded r x L b := by
  obtain ⟨t,c,d⟩:=j
  have a:=(slow s g i t (by omega)).1
  have :=surge s g i a v
  exact widePay a (by omega)

theorem tenPay (h : ten r A B b) : funded r A B b := by
  apply relay (P:=ten r) _ _ h
  · intro A B C D p q w k N s b t
    obtain ⟨j,l,e⟩:=t
    have :=Lake.first s
    have z:=nine s j
    by_cases v : k=0
    · have :=Lake.order s
      exact Or.inr ⟨(pass s j).1,by omega,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases c : 10*(27-p-q-w)≤2*q-p-w
    · have :=travel s (by omega) c
      exact Or.inr ⟨(pass s j).1,by omega,by omega⟩
    exact Or.inl (turn u.toStep (by omega) s.start ⟨j,l,e⟩ (by omega))
  intro L x y z R p q w u a i b t
  by_cases v : p+q+w≤26 ∧ 2*q-p-w<10*(27-p-q-w)
  · have h:=turn u.toStep v.1 a t v.2
    have :=h _ _ _ _ _ _ _ _ _ _ _ (.stop a) u i
    simpa using this
  have l:=t.2.1
  exact finishBill (d:=10) u.toStep a i (by omega) (fun d => ⟨l,by omega⟩) (by decide)

end E612.Cove
