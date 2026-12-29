import ShoalArc
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem plainPay (h : A-B≤b) : funded r A B b := by
  apply relay (P:=fun x L c => x-L≤c) _ _ h
  · intro A B C D p q w k N s b t
    have :=Lake.order s;right;omega
  intro L x y z R p q w u a i b t
  exact finishBill (d:=2) u.toStep a i (by omega)
    (fun g => by have :=(lowTotal u.toStep (by omega)).1;have :=u.hp;have :=u.hw;omega) (by decide)

theorem anglePay (f : limit n a c) (u : safe r a c A B b)
    (h : 2*(A-B)≤n*b) : funded r A B b := by
  apply relay (P:=fun x L d => safe r a c x L d ∧ 2*(x-L)≤n*d) _ _ ⟨u,h⟩
  · intro A B C D p q w k N s b t
    have i : safe r a c C D (b-2*k) :=
      Int.le_trans t.1 (Int.mul_le_mul_of_nonneg_left (growing s b) (sqr c))
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s
      have :=t.2
      exact Or.inr ⟨i,by rw [v,Int.mul_zero,Int.sub_zero];omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    rcases dichotomy f t.1 u.toStep (by omega) with j|j
    · have :=travel s (by omega) j;have :=t.2
      exact Or.inr ⟨i,by grind⟩
    exact Or.inl (plainPay j)
  intro L x y z R p q w s a0 i b t
  have n0 : 0<n := by have :=f.1;omega
  have b0 : 0≤b := Int.le_of_mul_le_mul_left (by rw [Int.mul_zero];have :=t.2;omega : n*0≤n*b) n0
  by_cases g : x-L≤b
  · have :=plainPay (r:=r) g _ _ _ _ _ _ _ _ _ _ _ (.stop a0) s i
    simpa using this
  exact finishBill s.toStep a0 i b0 (fun v => ⟨t.2,(dichotomy f t.1 s.toStep v).resolve_right g⟩) n0

theorem unlimited (u : safe r 25 3 A B b) (h : 0≤b) : funded r A B b := by
  apply relay (P:=fun x L d => safe r 25 3 x L d ∧ 0≤d) _ _ ⟨u,h⟩
  · intro A B C D p q w k N s b t
    have :=Lake.first s
    by_cases v : k=0
    · exact Or.inr ⟨Int.le_trans t.1 (Int.mul_le_mul_of_nonneg_left (growing s b) (sqr 3)),by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    have :=u.hp;have :=u.hw
    rcases dichotomy (anyRate 48 (by decide)) t.1 u.toStep (by omega) with j|j
    · omega
    exact Or.inl (plainPay j)
  intro L x y z R p q w s a0 i b t
  apply finishBill (d:=2) s.toStep a0 i t.2 _ (by decide)
  intro g
  have :=s.hp;have :=s.hw;have :=(lowTotal s.toStep (by omega)).1
  have :=dichotomy (anyRate 48 (by decide)) t.1 s.toStep g;omega
end E612.Shoal
