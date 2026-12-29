import StairPeak
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

structure Menu where
  size : Nat
  pos : 0<size
  slope : Nat → Rat
  nonneg : ∀ i, i<size → 0≤slope i
  start : slope 0=0

abbrev Bound := Nat → Rat
variable {M0 : Menu} {F0 G0 : Bound}
def Within (M0 : Menu) (F0 : Bound) (t u : Rat) :=
  ∀ i, i<M0.size → t≤F0 i+M0.slope i*u

def testAt (M0 : Menu) (F0 G0 : Bound) (l o : Rat) (m : Nat) : Request := fun i ν =>
  (∃ j, j<M0.size ∧ M0.slope m≤M0.slope j ∧
   F0 j+(M0.slope j-M0.slope m)*ν+i*(o-l)≤G0 m) ∨
  (∃ j, j<m ∧ M0.slope j≤M0.slope m ∧
   G0 j+(M0.slope j-M0.slope m)*ν≤G0 m)

structure Band (r : Int) (M0 : Menu) (F0 G0 : Bound) (l o κ : Rat) : Prop where
  same : ∀ m, m<M0.size → F0 m≤G0 m
  pay : ∀ m, m<M0.size → Allows r (testAt M0 F0 G0 l o m) (M0.slope m) l o κ

theorem transport (band : Band r M0 F0 G0 l o κ)
    (s : Road r δ μ φ ψ τ) (a : l≤φ) (b : δ≤o) (d : κ≤μ)
    (h : Within M0 F0 e μ) : Within M0 G0 (e+τ) ψ := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨i,ν,h0,h1,h2,h3,h4⟩:=peak (band.pay m hm) (M0.nonneg m hm) s a b d
    have :=Rat.mul_le_mul_of_nonneg_left (show δ-φ≤o-l by grind) h0
    rcases h4 with z|⟨j,hj,h5,h6⟩|⟨j,hj,h5,h6⟩
    · subst i
      have :=band.same m hm
      have :=h m hm
      grind
    · have :=h j hj
      have :=Rat.mul_le_mul_of_nonneg_left h1 (show 0≤M0.slope j-M0.slope m by grind)
      grind
    have :=ih j hj (by omega)
    have :=Rat.mul_le_mul_of_nonneg_left h2 (show 0≤M0.slope m-M0.slope j by grind)
    grind
end E612.Stair
