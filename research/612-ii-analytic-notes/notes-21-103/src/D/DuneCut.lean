import DuneRule
namespace E612.Dune
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

inductive Mark (r : Int) (l o κ : Rat) : Rat → Rat → Rat → Prop where
| base (i : Rat) : Mark r l o κ i l 0
| merge {i f g u v : Rat} (a : Mark r l o κ i f g) (b : Mark r l o κ i u v) :
    Mark r l o κ i f v
| send {i j f g u v h : Rat} (t : 0≤i) (d : i≤j) (a : Mark r l o κ i f g)
    (b : Mark r l o κ j u v) (s : advanceBy r f o (j-i) h v) : Mark r l o κ j h v
| pull {i j f g u v h : Rat} (t : j≤κ) (d : i≤j) (a : Mark r l o κ i f g)
    (b : Mark r l o κ j u v) (s : retreatBy r f o (j-i) h v) : Mark r l o κ i f h
| weaken {i f g u v : Rat} (a : Mark r l o κ i f g) (b : u≤f) (c : v≤g) :
    Mark r l o κ i u v

theorem predict (m : Mark r l o κ i f g)
    (a : l≤W r ξ η) (b : ξ-η≤o)
    (s : Walk r ξ η α β i) (t : Walk r α β μ ν (κ-i)) :
    f≤W r α β ∧ g≤α-β := by
  induction m generalizing α β with
  | base =>
    have :=span s;grind
  | merge _ _ ih jh => exact ⟨(ih s t).1,(jh s t).2⟩
  | @send i j f g u v h l0 ji d1 d2 p ih jh =>
    obtain ⟨x,y,k1,k2⟩:=atTime s l0 ji
    have H:=ih k1 (castWalk (.join k2 t) (by grind))
    have L:=jh s t
    have :=span k1
    exact ⟨Rat.le_of_lt (forward p k2 H.1 (by grind) L.2), L.2⟩
  | @pull i j f g u v h l0 ji d1 d2 p ih jh =>
    obtain ⟨x,y,k1,k2⟩:=atTime t (δ:=j-i) (by grind) (by grind)
    have H:=ih s t
    have L:=jh (castWalk (.join s k1) (by grind)) (castWalk k2 (by grind))
    have :=span s
    exact ⟨H.1,Rat.le_of_lt (backward p k1 H.1 (by grind) L.2)⟩
  | weaken _ _ _ ih =>
    have :=ih s t;grind

def contradictionAt (r : Int) (l o κ : Rat) :=
    ∃ f g, Mark r l o κ 0 f g ∧ o<g

theorem stop (u : contradictionAt r l o κ) (a : l≤W r A B) (b : (A:Rat)-B≤o)
    (d : B≤A) : absent r A B κ := by
  intro ξ η s
  obtain ⟨f,g,m,v⟩:=u
  have :=predict m a b (hold r (Rat.intCast_le_intCast.mpr d)) (castWalk s (by grind))
  grind

theorem pay (u : contradictionAt r l o κ) (a : l≤W r A B) (b0 : (A:Rat)-B≤o)
    (d : B≤A) (g0 : 2*A≤15*r) (d0 : 0≤κ) (v : 2*κ≤b) :
    funded r A B b :=
  sufficient g0 d0 v (stop u a b0 d)

end E612.Dune
