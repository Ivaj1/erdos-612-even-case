import PortTilt
namespace E612.Port
open Sea Hill Bank Bridge Lake Beam Reef
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def goal (r : Int) := 4004*(7356*r-56000)

theorem flow (t : Below r A B X Y M N h) (hr : 80≤r) (g : M=h) :
    ramp r A B≤ramp r X Y+40040*812*M := by
  induction t with
  | stop => omega
  | @move L x y z R p q w X Y M N h a b s t ih =>
    by_cases v : 0<over r x L
    · have :=sloping s hr a v;have :=ih (by omega);omega
    have :=Basin.flow (Lake.forget (Below.move a b s t))
    have l : 0≤over r X Y := by unfold over;omega
    unfold ramp;omega

def pair (r t u : Int) :=
   (27*r-57≤t ∧ 79*(27*r-57)+324≤u) ∨
   (269*r-900≤10*t ∧ 67*(269*r-900)+3360*r≤10*u)

theorem front (a : sector r A B) (hr : 80≤r) (j : 0≤k) (e : 14*r-51-k≤A+B)
    (l : 2*A+B+10*k<27*r-57) (f : ramp r A B+40040*406*(k-7)<goal r) :
    269*r-900≤10*(2*A+B+12*k) := by
  have t:=Basin.floorPool (x:=A) (L:=B) (by omega : 16≤r)
  have :=a.1
  unfold ramp goal over at f
  have : 5*(r/5)≤r := by omega
  omega

theorem choice (a : sector r A B) (hr : 80≤r) (j : 0≤k) (e : 14*r-51-k≤A+B ∨ 27*r-57-k≤2*A+B)
    (i : 1≤B) (f : ramp r A B+40040*406*(k-7)<goal r) :
    pair r (2*A+B+12*k) (67*(2*A+B+12*k)+24*rail r A B) := by
  by_cases q0 : 27*r-57≤2*A+B+10*k
  · have :=a.2.1
    apply Or.inl
    unfold rail;omega
  have g : 14*r-51-k≤A+B := by omega
  have :=front a hr j g (by omega) f
  have h : 14*r≤rail r A B := by unfold rail;omega
  exact Or.inr ⟨by omega,by omega⟩
end E612.Port
