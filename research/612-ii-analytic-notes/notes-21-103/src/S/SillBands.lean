import SillBill
namespace E612.Sill
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem first (d : 16≤r) (s : Paid r ξ η α β τ p q w) (t : SafeAt r ξ η ι)
    (u : 6*(ξ-η)≤r) :
    SafeAt r α β (ι-weight p q w*τ) := by
  obtain ⟨a,b,c⟩:=charge d s t
  apply done b c
  have :=details s
  have i:=(formJ d (ξ-η)).1 (by grind)
  have j:=(formJ d (α-β)).1 (by grind)
  have :=drain s (normal s t.1).1;grind

theorem second (d : 16≤r) (s : Paid r ξ η α β τ p q w) (t : SafeAt r ξ η ι)
    (l : r≤6*(α-β)) (u : 2*(ξ-η)≤r) :
    SafeAt r α β (ι-weight p q w*τ) := by
  obtain ⟨a,b,c⟩:=charge d s t
  apply done b c
  have :=details s
  have i:=(formJ d (ξ-η)).2.1 (by grind) (by grind)
  have j:=(formJ d (α-β)).2.1 (by grind) (by grind)
  by_cases h : J r (α-β)≤4180*(ι-weight p q w*τ)
  · exact h
  have k:=(speedAt d s t.1 c).1 l (by grind) (by grind)
  have :=drain s k;grind

theorem third (d : 16≤r) (s : Paid r ξ η α β τ p q w) (t : SafeAt r ξ η ι)
    (l : r≤2*(α-β)) (u : 10*(ξ-η)≤9*r) :
    SafeAt r α β (ι-weight p q w*τ) := by
  obtain ⟨a,b,c⟩:=charge d s t
  apply done b c
  have :=details s
  have i:=(formJ d (ξ-η)).2.2.1 (by grind) (by grind)
  have j:=(formJ d (α-β)).2.2.1 (by grind) (by grind)
  by_cases h : J r (α-β)≤4180*(ι-weight p q w*τ)
  · exact h
  have k:=(speedAt d s t.1 c).2.1 l (by grind)
  have :=drain s k;grind

theorem fourth (d : 16≤r) (s : Paid r ξ η α β τ p q w) (t : SafeAt r ξ η ι)
    (l : 9*(r:Rat)≤10*(α-β))  :
    SafeAt r α β (ι-weight p q w*τ) := by
  obtain ⟨a,b,c⟩:=charge d s t
  apply done b c
  have :=details s
  have i:=(formJ d (ξ-η)).2.2.2 (by grind)
  have j:=(formJ d (α-β)).2.2.2 (by grind)
  by_cases h : J r (α-β)≤4180*(ι-weight p q w*τ)
  · exact h
  have k:=(speedAt d s t.1 c).2.2 l (by grind)
  have :=drain s k;grind
end E612.Sill
