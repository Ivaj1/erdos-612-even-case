import LagoonAllowance
namespace E612.Dune
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

abbrev CurveR := Rat → Rat → Rat
def beam (b c : Int) : CurveR := fun ρ η => (b:Rat)*η+(c:Rat)*ρ
def lower (A B : CurveR) : CurveR := fun ρ η => min (A ρ η) (B ρ η)

def Scaled (S : Curve) (T : CurveR) := ∀ {r L k : Int} {η : Rat},
    0<k → (k:Rat)*η=L → (S (k*r) L:Rat)=(k:Rat)*T r η

theorem affine (b c : Int) : Scaled (Lagoon.line b c) (beam b c) := by
  intro r L k η a e
  have :=congrArg (fun t=>(b:Rat)*t) e
  unfold Lagoon.line beam;grind
theorem combine {S P : Curve} {T Q : CurveR} (a : Scaled S T) (b : Scaled P Q) :
    Scaled (clip S P) (lower T Q) := by
  intro r L k η v e
  have g:=a (r:=r) v e;have j:=b (r:=r) v e
  have l:=Rat.intCast_lt_intCast.mpr v
  have i : (0:Rat)<k := by grind
  unfold lower clip;rw [Int.min_def,Rat.min_def]
  by_cases t : S (k*r) L≤P (k*r) L
  · have u:=Rat.intCast_le_intCast.mpr t
    have :=Rat.le_of_mul_le_mul_left (show (k:Rat)*T r η≤(k:Rat)*Q r η by grind) i
    grind
  have u:=Rat.intCast_lt_intCast.mpr (show P (k*r) L<S (k*r) L by omega)
  have f : ¬T r η≤Q r η := by
    intro eq
    have :=Rat.mul_le_mul_of_nonneg_left eq (Rat.le_of_lt i);grind
  grind

def h0 := beam 4896 0
theorem morph0 : Scaled g0 h0 := affine _ _
def h1 := lower h0 (beam 3744 576)
theorem morph1 : Scaled g1 h1 := combine morph0 (affine _ _)
def h2 := lower h1 (beam 2880 1152)
theorem morph2 : Scaled g2 h2 := combine morph1 (affine _ _)
def h3 := lower h2 (beam 2448 1476)
theorem morph3 : Scaled g3 h3 := combine morph2 (affine _ _)
def h4 := lower h3 (beam 2304 1620)
theorem morph4 : Scaled g4 h4 := combine morph3 (affine _ _)
def h5 := lower h4 (beam 1584 2700)
theorem morph5 : Scaled g5 h5 := combine morph4 (affine _ _)
def h6 := lower h5 (beam 1152 3708)
theorem morph6 : Scaled g6 h6 := combine morph5 (affine _ _)
def h7 := lower h6 (beam 864 4860)
theorem morph7 : Scaled g7 h7 := combine morph6 (affine _ _)
def W (r : Int) (ξ η : Rat) := 576*ξ+h7 r η
theorem exactW (r A B : Int) : W r A B=((576*A+g7 r B:Int):Rat) := by
  have t:=morph7 (r:=r) (k:=1) (L:=B) (η:=B) (by decide) (by grind)
  unfold W
  rw [Int.one_mul] at t;grind

theorem costW (s0 : Stage r A B C D p q w k N) (g0 : 2*A≤15*r)
    (e : v=27-p-q-w) (l : 0<k) (u : (27-(p:Rat)-q-w)*τ=k) :
    W r ((A:Rat)-((q:Rat)-w)*τ) ((B:Rat)+((q:Rat)-p)*τ) ≤ W r C D := by
  have t:=Lake.first s0
  have g : 0<v := by omega
  have gv := Rat.intCast_lt_intCast.mpr g
  have eq:=congrArg (fun i : Int => (i:Rat)) e
  have u0 : (v:Rat)*τ=k := by grind
  have u1:=congrArg (fun t=>((q:Rat)-p)*t) u0
  have u2:=congrArg (fun t=>((q:Rat)-w)*t) u0
  have d:=morph7 (r:=r) (L:=v*B+k*(q-p)) (η:=(B:Rat)+((q:Rat)-p)*τ) g (by grind)
  have f:=Rat.intCast_le_intCast.mpr (charged s0 g0 e)
  rw [exactW]
  apply Rat.le_of_mul_le_mul_left _ (show (0:Rat)<v by grind)
  unfold W;grind
end E612.Dune
