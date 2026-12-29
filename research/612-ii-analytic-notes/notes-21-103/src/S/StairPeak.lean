import StairCut
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

abbrev Request := Rat → Rat → Prop
def Witness (P : Request) (θ δ μ φ ψ τ : Rat) :=
  ∃ i ν, 0≤i ∧ μ≤ν ∧ ν≤ψ ∧ τ-θ*(ψ-μ)≤i*(δ-φ) ∧ (i=0 ∨ P i ν)

theorem unionPeak {P : Request} (s : Witness P θ δ μ ι ζ i)
    (t : Witness P θ ι ζ φ ψ j) (a : ι≤δ) (b : φ≤ι) :
    Witness P θ δ μ φ ψ (i+j) := by
  obtain ⟨x,u,hx,d,e,k,f⟩:=s
  obtain ⟨y,v,hy,l,m,r,g⟩:=t
  by_cases c : y≤x
  · have :=Rat.mul_le_mul_of_nonneg_right c (show 0≤ι-φ by grind)
    exact ⟨x,u,hx,d,by grind,by grind,f⟩
  have :=Rat.mul_le_mul_of_nonneg_right (show x≤y by grind) (show 0≤δ-ι by grind)
  exact ⟨y,v,hy,by grind,m,by grind,g⟩

def Allows (r : Int) (P : Request) (θ l o κ : Rat) :=
  ∀ {p q w : Int} {ξ η α β τ : Rat}, Paid r ξ η α β τ p q w →
    l≤α-β → α-β≤o → κ≤Dune.W r α β →
    ∃ i, 0≤i ∧ weight p q w*τ-θ*(Dune.W r α β-Dune.W r ξ η)≤i*(ξ-η-(α-β)) ∧
      (i=0 ∨ P i (Dune.W r α β))

theorem peak {P : Request} (a : Allows r P θ l o κ) (u : 0≤θ)
    (s : Road r δ μ φ ψ τ) (b : l≤φ) (c : δ≤o) (d : κ≤μ) :
    Witness P θ δ μ φ ψ τ := by
  induction s with
  | @drift δ μ φ ψ i j =>
    have :=Rat.mul_le_mul_of_nonneg_left j u
    exact ⟨0,μ,by grind,by grind,j,by grind,Or.inl rfl⟩
  | @move ξ η α β τ p q w j =>
    have :=details j
    obtain ⟨x,v,h,f⟩:=a j b (by grind) (by grind)
    exact ⟨x,_,v,by grind,by grind,h,f⟩
  | join s t ih jh =>
    have i:=basic s;have j:=basic t
    exact unionPeak (ih (by grind) c d) (jh b (by grind) (by grind)) i.1 j.1
end E612.Stair
