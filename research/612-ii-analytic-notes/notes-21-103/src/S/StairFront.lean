import StairRay
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def DoubleBound (r : Int) (κ o π ρ : Rat) :=
  ∃ M0 F G, Series r M0 κ 0 o F G ∧ Within M0 F 0 κ ∧ Within M0 F ρ (κ+23040*ρ) ∧ G 0<π

theorem interpolate {M0 : Menu} {F0 : Bound}
    (a : Within M0 F0 0 κ) (b : Within M0 F0 ρ (κ+23040*ρ))
    (v : e≤ρ) (i : 0≤e) (j : κ+23040*e≤μ) :
    Within M0 F0 e μ := by
  intro m hm
  have :=M0.nonneg m hm
  have :=Rat.mul_le_mul_of_nonneg_left j (M0.nonneg m hm)
  by_cases d : 1≤23040*M0.slope m
  · have :=Rat.mul_le_mul_of_nonneg_right d i
    have :=a m hm
    grind
  have :=Rat.mul_nonneg (show 0≤1-23040*M0.slope m by grind) (show 0≤ρ-e by grind)
  have :=b m hm
  grind

theorem closeFront (p : DoubleBound r κ o π ρ) (s : Dune.Walk r ξ η α β τ)
    (a : ξ-η≤o) (v : e≤ρ) (i : 0≤e) (j : κ+23040*e≤Dune.W r ξ η) : e+τ<π := by
  obtain ⟨M0,F,G,x,y,k,z⟩:=p
  have t:=span s
  have full : Road r o (Dune.W r ξ η) 0 (Dune.W r α β) τ := by
    have :=Road.join (Road.join (.drift a Rat.le_refl) (reach s))
      (.drift (show (0:Rat)≤α-β by grind) Rat.le_refl)
    rwa [show (0:Rat)+τ+0=τ by grind] at this
  have h:=across x full (by grind) (interpolate y k v i j) 0 M0.pos
  rw [M0.start] at h;grind

theorem fromTwo (p : DoubleBound r κ o π ρ) (v : 0≤π) (w : 0≤θ)
    (a : π≤θ+ρ) (f : κ+2016*π≤Dune.W r A B+2016*θ)
    (g : κ+23040*π≤Dune.W r A B+23040*θ)
    (d : (A:Rat)-B≤o) : absent r A B θ := by
  by_cases h : π≤θ
  · obtain ⟨M0,F,G,x,y,k,z⟩:=p
    exact later (r:=r) (A:=A) (B:=B) (o:=o) (κ:=κ) ⟨_,_,_,x,y,z⟩ v h f d
  intro ξ η s
  have :=closeFront p s d (e:=π-θ) (by grind) (by grind) (by grind)
  grind
end E612.Stair
