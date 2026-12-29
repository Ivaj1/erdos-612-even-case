import StairFace
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem unitBound {P : Request} (f : Face r P θ l o κ) (e : 0≤θ) :
    Allows r P θ l o κ := by
  intro p q w ξ η α β τ s a d h
  have :=details s
  have m:=contained s (μ:=α) (ν:=β) (by grind) (by grind) (by grind) (by grind)
  obtain ⟨b,c,v,t,j⟩:=active r β
  obtain ⟨i,k,g,y⟩:=f s.kind m a d h v t
  refine ⟨i,k,?_,y⟩
  have h1:=Rat.mul_le_mul_of_nonneg_right g s.time
  have h2:=Rat.mul_le_mul_of_nonneg_left (j η) e
  have h3:=congrArg (fun x=>i*x) s.down
  have h4:=congrArg (fun x=>i*x) s.up
  have h5:=congrArg (fun x=>576*θ*x) s.down
  have h6:=congrArg (fun x=>(b:Rat)*θ*x) s.up
  have h7a:=congrArg (fun x=>θ*x) t
  unfold Dune.W beam at *
  grind
structure Tile (r : Int) (M0 : Menu) (F0 G0 : Bound) (l o κ : Rat) : Prop where
  same : ∀ m, m<M0.size → F0 m≤G0 m
  face : ∀ m, m<M0.size → Face r (testAt M0 F0 G0 l o m) (M0.slope m) l o κ

theorem convert {M0 : Menu} {F0 G0 : Bound} (s : Tile r M0 F0 G0 l o κ) :
    Series r M0 κ l o F0 G0 :=
  .layer ⟨s.same,fun m h=>unitBound (s.face m h) (M0.nonneg m h)⟩
end E612.Stair
