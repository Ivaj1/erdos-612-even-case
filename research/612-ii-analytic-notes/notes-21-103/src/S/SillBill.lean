import SillWindows
import SillWidth
namespace E612.Sill
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def J (r : Int) (ζ : Rat) :=
  if 6*ζ≤r then 418*ζ else
  if 2*ζ≤r then 220*ζ+33*r else
  if 10*ζ≤9*r then 380*ζ-47*r else 220*ζ+97*r
def cap (r : Int) (ζ : Rat) := min (J r ζ) (1252*(r:Rat))
def SafeAt (r : Int) (ξ η ι : Rat) :=
  8064*(r:Rat)≤W r ξ η ∧ 867*(r:Rat)≤5*V12 r ξ η+660*ι ∧ cap r (ξ-η)≤4180*ι

theorem formJ (d : 16≤r) (ζ : Rat) :
    (6*ζ≤r → J r ζ=418*ζ) ∧
    (r≤6*ζ → 2*ζ≤r → J r ζ=220*ζ+33*r) ∧
    (r≤2*ζ → 10*ζ≤9*r → J r ζ=380*ζ-47*r) ∧
    (9*(r:Rat)≤10*ζ → J r ζ=220*ζ+97*r) := by
  have :=Rat.intCast_le_intCast.mpr d
  unfold J;grind

theorem upward (d : 16≤r) (t : ζ≤π) : cap r ζ≤cap r π := by
  have :=Rat.intCast_le_intCast.mpr d
  unfold cap J
  simp only [Rat.min_def];grind

theorem guard (d : 16≤r) (g : 2*ξ≤15*r) (t : 8064*(r:Rat)≤W r ξ η)
    (e : 1252*(r:Rat)≤4180*ι) : SafeAt r ξ η ι := by
  have :=Rat.intCast_le_intCast.mpr d
  have :=floorV d g t
  exact ⟨t,by grind,by unfold cap;rw [Rat.min_def];grind⟩

theorem nonneg (d : 16≤r) (t : SafeAt r ξ η ι) (g : η≤ξ) : 0≤ι := by
  have :=Rat.intCast_le_intCast.mpr d
  have h:=t.2.2
  unfold cap J at h
  rw [Rat.min_def] at h;grind

theorem charge (d : 16≤r) (s : Paid r ξ η α β τ p q w) (t : SafeAt r ξ η ι) :
    J r (ξ-η)≤4180*ι ∧ 8064*(r:Rat)≤W r α β ∧
    867*(r:Rat)≤5*V12 r α β+660*(ι-weight p q w*τ) := by
  have :=details s
  have :=payV s t.1
  have :=Rat.intCast_le_intCast.mpr d
  have :=spanBound s t.1
  obtain ⟨u,i,l⟩:=t
  unfold cap J at *
  rw [Rat.min_def] at l;grind

theorem done (i : 8064*(r:Rat)≤W r ξ η) (j : 867*(r:Rat)≤5*V12 r ξ η+660*ι)
    (h : J r (ξ-η)≤4180*ι) : SafeAt r ξ η ι :=
  ⟨i,j,by unfold cap;rw [Rat.min_def];grind⟩

theorem drain (s : Paid r ξ η α β τ p q w) (g : m*(27-p-q-w)≤2*q-p-w) :
    (m:Rat)*(weight p q w*τ)≤(ξ-η)-(α-β) := by
  have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr g) s.time
  have :=s.up;have :=s.down
  unfold weight;grind
end E612.Sill
