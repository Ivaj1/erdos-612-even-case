import SillAngles
namespace E612.Sill
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem normal (s : Paid r ξ η α β τ p q w) (t : 8064*(r:Rat)≤W r ξ η) :
    10*(27-p-q-w)≤2*q-p-w ∧
    (2*q-p-w<19*(27-p-q-w) → slow p q w) := by
  obtain ⟨L,x,y,z,R,m,a,g0,x1,y1,x2,y2⟩:=s.range
  have :=details s
  exact cases m s.kind.loss (threshold t (by grind) m.hr x1 (by grind : η≤z))

theorem screen (r : Int) (ξ η : Rat) : V12 r ξ η≤12*ξ+44*η+6*r := by
  unfold V12
  simp only [Rat.min_def];grind

theorem limits (d : 16≤r) (h : Kind p q w) (a : slow p q w)
    (t : cell r p q w ξ η) :
    (r≤6*(ξ-η) → 2*(ξ-η)≤r → 90*ξ+176*η≤790*r) ∧
    (9*(r:Rat)≤10*(ξ-η) → 90*ξ+176*η≤780*r) ∧
    (r≤2*(ξ-η) → 2*q-p-w<11*(27-p-q-w) → 90*ξ+176*η≤780*r) := by
  have :=Rat.intCast_le_intCast.mpr d
  rcases lowOrSum h a t d with i|i|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · grind
  · grind
  · obtain ⟨_,_,f,g,_⟩:=t
    unfold Dune.side at f g
    rw [show Dune.edge 5=4 by decide] at f
    rw [show Dune.edge 4=5 by decide] at g
    grind
  obtain ⟨_,_,f,g,_⟩:=t
  unfold Dune.side at f
  rw [show Dune.edge 4=5 by decide] at f
  grind

theorem speedAt (d : 16≤r) (s : Paid r ξ η α β τ p q w) (t : 8064*(r:Rat)≤W r ξ η)
    (h : 867*(r:Rat)≤5*V12 r α β+660*ι) :
    (r≤6*(α-β) → 2*(α-β)≤r → 4180*ι<220*(α-β)+33*r →
       19*(27-p-q-w)≤2*q-p-w) ∧
    (r≤2*(α-β) → 4180*ι<220*(α-β)+97*r →
       11*(27-p-q-w)≤2*q-p-w) ∧
    (9*(r:Rat)≤10*(α-β) → 4180*ι<220*(α-β)+97*r →
       19*(27-p-q-w)≤2*q-p-w) := by
  by_cases i : 19*(27-p-q-w)≤2*q-p-w
  · have :=s.kind.loss
    exact ⟨fun _ _ _=>i,fun _ _=>by omega,fun _ _=>i⟩
  have :=details s
  have c:=contained s (μ:=α) (ν:=β) (by grind) (by grind) (by grind) (by grind)
  have :=Rat.intCast_le_intCast.mpr d
  have l:=limits d s.kind ((normal s t).2 (by omega)) c
  have f:=screen r α β
  constructor
  · intro j k v;have :=l.1 j k;grind
  constructor
  · intro j k
    by_cases v : 11*(27-p-q-w)≤2*q-p-w
    · exact v
    have :=l.2.2 j (by omega);grind
  intro j k;have :=l.2.1 j;grind
end E612.Sill
