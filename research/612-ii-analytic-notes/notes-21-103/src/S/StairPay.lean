import StairSeries
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def Barrier (r : Int) (κ o π : Rat) : Prop :=
  ∃ M0 F G, Series r M0 κ 0 o F G ∧ Within M0 F 0 κ ∧ G 0<π

theorem limitRoad (p : Barrier r κ o π) (s : Road r δ μ φ ψ τ)
    (a : δ≤o) (b : κ≤μ) (c : 0≤φ) : τ<π := by
  obtain ⟨M0,F,G,x,y,z⟩:=p
  have full : Road r o κ 0 ψ τ := by
    have :=Road.join (Road.join (.drift a b) s) (.drift c (by exact Rat.le_refl))
    rwa [show (0:Rat)+τ+0=τ by grind] at this
  have h:=across x full (by grind) y 0 M0.pos
  rw [M0.start] at h;grind

theorem limitWalk (p : Barrier r κ o π) (s : Dune.Walk r ξ η α β τ)
    (a : ξ-η≤o) (b : κ≤Dune.W r ξ η) : τ<π := by
  have :=span s
  exact limitRoad p (reach s) a b (by grind)

theorem later (p : Barrier r κ o π) (v : 0≤π) (w : π≤θ)
    (f : κ+2016*π≤Dune.W r A B+2016*θ) (d : (A:Rat)-B≤o) :
    absent r A B θ := by
  intro ξ η s
  obtain ⟨x,y,h1,h2⟩:=halves s v w
  have :=span h1
  have :=limitWalk p h2 (by grind) (by grind)
  grind

theorem paid (p : Barrier r κ o π) (v : 0≤π) (w : 2*π≤b)
    (f : κ+2016*π≤Dune.W r A B+1008*b) (d : (A:Rat)-B≤o) (g : 2*A≤15*r) :
    funded r A B b := by
  let θ:=(b:Rat)/2
  have h : θ*2=b := Rat.div_mul_cancel (by decide)
  exact sufficient g (κ:=θ) (by grind) (by grind) (later p v (by grind) (by grind) d)
end E612.Stair
