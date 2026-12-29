import QuayHinge
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem four (s : Step r L x y z R p q w) (a : L≤x) (i : zone r x L)
    (g : p+q+w≤26) (f : 2*(2*q-p-w)<23*(27-p-q-w)) :
    5*(x-L)≤18*r := by
  obtain ⟨_,_,_,_,u⟩:=upperClip s g
  have :=s.hp;have :=s.hw;have :=lowTotal s (by omega)
  have :=s.left;have :=plain i;have :=s.hr
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega)
    with rfl|rfl|rfl|rfl|rfl|k
  · have :=u 1 0 10 3 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases c : 8<p
    · have :=u 1 5 14 5 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 1 0 8 5 (by decide) (by decide) (by omega) (by omega)
    by_cases h : L≤r
    · have :=s.first;have :=s.triple
      by_cases d : p≤7
      · have :=u 1 0 7 5 (by decide) (by decide) (by omega) (by omega);omega
      have : p=8 := by omega
      subst p;omega
    have :=Cove.widen s g (by omega) (by omega : p≤8) (by decide);omega
  · have :=u 1 0 7 8 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 0 6 10 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 0 5 12 (by decide) (by decide) (by omega) (by omega);omega
  have :=(capR s g).2
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p≤4) (by omega : 0≤r);omega

def upper (r x L b : Int) := guard r x L b ∧ 100*(x-L)+60*r≤575*b

theorem intoTen (s : Step r L x y z R p q w) (a : L≤x) (i : upper r x L b)
    (g : p+q+w≤26) (f : 2*(2*q-p-w)<23*(27-p-q-w)) : ten r x L b := by
  have :=four s a i.1.2.1 g f;have :=i.2;have :=s.hr
  exact ⟨i.1,by omega⟩

theorem upperPay (h : upper r A B b) : funded r A B b := by
  apply relay (P:=upper r) _ _ h
  · intro A B C D p q w k N s b t
    have l:=t.2
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s
      exact Or.inr ⟨stay s t.1,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases c : 23*(27-p-q-w)≤2*(2*q-p-w)
    · have :=speed s (by omega) c
      exact Or.inr ⟨stay s t.1,by omega⟩
    exact Or.inl (tenPay (intoTen u.toStep s.start t (by omega) (by omega)))
  intro L x y z R p q w u a i b t
  by_cases v : p+q+w≤26 ∧ 2*(2*q-p-w)<23*(27-p-q-w)
  · have h:=tenPay (intoTen u.toStep a t v.1 v.2)
    have :=h _ _ _ _ _ _ _ _ _ _ _ (.stop a) u i
    simpa using this
  have l:=t.2;have :=u.hr
  exact doubleBill (d:=23) u.toStep a i (by omega) (fun d => ⟨by omega,by omega⟩) (by decide)

end E612.Quay
