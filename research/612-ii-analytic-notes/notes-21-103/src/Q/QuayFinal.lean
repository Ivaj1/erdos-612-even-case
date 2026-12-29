import QuayJoin
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem cover (h : outer r A B b) : funded r A B b := by
  apply relay (P:=outer r) _ _ h
  · intro A B C D p q w k N s b t
    obtain ⟨hr,j,l,e⟩:=t
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s;have :=(pass s j).2
      exact Or.inr ⟨hr,(pass s j).1,by omega,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases c : 19*(27-p-q-w)≤2*q-p-w
    · have :=travel s (by omega) c
      have m : 697≤fare r A p q w := by unfold fare;rw [ite_eq_left c];omega
      have :=Int.mul_le_mul_of_nonneg_right m s.debit
      have :=pay s j (by omega)
      exact Or.inr ⟨hr,(pass s j).1,by omega,by omega⟩
    exact Or.inl (turnOuter u.toStep s.start ⟨hr,j,l,e⟩ (by omega) (by omega))
  intro L x y z R p q w u a i b t
  by_cases v : p+q+w≤26 ∧ 2*q-p-w<19*(27-p-q-w)
  · have h:=turnOuter u.toStep a t v.1 v.2
    have :=h _ _ _ _ _ _ _ _ _ _ _ (.stop a) u i
    simpa using this
  have l:=t.2.2.2;have :=t.1
  exact finishBill (d:=19) u.toStep a i (by omega) (fun d => ⟨by omega,by omega⟩) (by decide)

theorem family (h : 80≤r) (g : 2*X=14*r+2) (l : 2*Y=r+8) (v : r-9≤b) :
    funded r X Y b := by
  apply cover
  unfold outer zone coin cut;omega

theorem whole (k : Int) (g : 40≤k) :
    Below (2*k) (26*k-9) (2*k-1) (14*k+1) (k+4) (k-1) 0 (k-1) ∧
    Window (2*k) (k+4) (14*k+1) (39*k-5) (k+11) (14*k-14) 9 16 1 ∧
    funded (2*k) (14*k+1) (k+4) (2*(k-1)-Reef.tag (2*k) (26*k-9) (2*k-1)) := by
  have :=Reef.tagBound (by omega : 16≤2*k)
    (show sector (2*k) (26*k-9) (2*k-1) by unfold sector;omega)
  exact ⟨Tide.arrival k g,Tide.available k g,family (by omega) (by omega) (by omega) (by omega)⟩
theorem capSeven (hr : 357≤r) (g : 7*r+2≤X) (i : 2*X≤15*r)
    (l : 12*r≤X+10*Y) (v : r-9≤b)
    (t : 41*(r-b)≤9*(X+10*Y-12*r)) :
    funded r X Y b := by
  apply cover
  unfold outer zone coin cut;omega
end E612.Quay
