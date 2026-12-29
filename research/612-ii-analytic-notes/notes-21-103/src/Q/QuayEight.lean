import QuayFive
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def eight (r x L b : Int) := zone r x L ∧ 2*(x-L)≤8*b ∧
   41*(53*r-140)≤4*coin r x L+656*b

theorem lower (s : Step r L x y z R p q w) (a : L≤x) (i : eight r x L b)
    (g : p+q+w≤26) (f : 2*q-p-w<8*(27-p-q-w)) : funded r x L b := by
  have :=rush s a i.1 g f
  have d:=i.2.2
  unfold coin cut at d
  exact basePay i.1 (by omega)

theorem eightPay (h : eight r A B b) : funded r A B b := by
  apply relay (P:=eight r) _ _ h
  · intro A B C D p q w k N s b t
    obtain ⟨j,l,e⟩:=t
    have :=Lake.first s
    have z:=eightGain s j
    by_cases v : k=0
    · have :=Lake.order s
      exact Or.inr ⟨(pass s j).1,by omega,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases c : 8*(27-p-q-w)≤2*q-p-w
    · have :=travel s (by omega) c
      exact Or.inr ⟨(pass s j).1,by omega,by omega⟩
    exact Or.inl (lower u.toStep s.start ⟨j,l,e⟩ (by omega) (by omega))
  intro L x y z R p q w u a i b t
  by_cases v : p+q+w≤26 ∧ 2*q-p-w<8*(27-p-q-w)
  · have h:=lower u.toStep a t v.1 v.2
    have :=h _ _ _ _ _ _ _ _ _ _ _ (.stop a) u i
    simpa using this
  have l:=t.2.1
  exact finishBill (d:=8) u.toStep a i (by omega) (fun d => ⟨l,by omega⟩) (by decide)

theorem sprint (s : Step r L x y z R p q w) (a : L≤x) (i : zone r x L)
    (g : p+q+w≤26) (f : 2*q-p-w<10*(27-p-q-w)) (hr : 80≤r)
    (d : r<5*(x-L)) :
    5*(19*x+29*L)≤576*r-1440 := by
  obtain ⟨_,_,_,_,u⟩:=upperClip s g
  have :=s.hp;have :=s.hw;have :=lowTotal s (by omega)
  have :=s.left;have :=plain i
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega)
    with rfl|rfl|rfl|rfl|rfl|k
  · have :=u 1 1 11 3 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 9 6 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases c : 5≤p
    · have :=u 19 29 182 8 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 1 0 4 8 (by decide) (by decide) (by omega) (by omega)
    have :=Cove.widen s g (by omega) (by omega : p≤4) (by decide);omega
  · by_cases c : 4≤p
    · have :=u 19 29 163 10 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 1 0 3 10 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 5 13 (by decide) (by decide) (by omega) (by omega);omega
  have :=(capR s g).1
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p+w≤4) (by omega : 0≤r);omega

end E612.Quay
