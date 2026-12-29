import DuneCurve
namespace E612.Dune
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def weight (p q w : Int) := 27-(p:Rat)-q-w

theorem gates {T : Gate} {P : Account} (f : Safe T (plane b c P) (Lagoon.line b c))
    (d : Step r L x y z R p q w) (a : L≤x) (g : 2*x≤15*r)
    (l : p+q+w≤26) (h : T r z)
    (e : 2016*(27-p-q-w)≤P r R z (27-p-q-w)) :
    576*(q-w)+2016*(27-p-q-w)≤b*(q-p) := by
  have v:=f.move d a g h (h:=0) (by decide) (by omega)
  rw [f.start,show 0-(p+q+w-27)=27-p-q-w by omega] at v
  have i:=congrArg (fun u=>b*u) d.left
  have :=d.right;unfold plane Lagoon.line at v;grind

def Tally (r z p q w : Int) : Prop :=
  576*(q-w)+2016*(27-p-q-w)≤4896*(q-p) ∧
  (trigger1 r z → 576*(q-w)+2016*(27-p-q-w)≤3744*(q-p)) ∧
  (trigger2 r z → 576*(q-w)+2016*(27-p-q-w)≤2880*(q-p)) ∧
  (trigger3 r z → 576*(q-w)+2016*(27-p-q-w)≤2448*(q-p)) ∧
  (trigger4 r z → 576*(q-w)+2016*(27-p-q-w)≤2304*(q-p)) ∧
  (trigger5 r z → 576*(q-w)+2016*(27-p-q-w)≤1584*(q-p)) ∧
  (trigger6 r z → 576*(q-w)+2016*(27-p-q-w)≤1152*(q-p)) ∧
  (trigger7 r z → 576*(q-w)+2016*(27-p-q-w)≤864*(q-p))

theorem tally (d : Step r L x y z R p q w) (a : L≤x) (g : 2*x≤15*r)
    (l : p+q+w≤26) : Tally r z p q w := by
  have b0:=ordered d.hr (h:=27-p-q-w) (by omega) R z
  have e : 2016*(27-p-q-w)≤pay7 r R z (27-p-q-w) := by unfold pay7;omega
  exact ⟨gates safe0 d a g l trivial (by omega),
    fun u=>gates safe1 d a g l u (by omega),
    fun u=>gates safe2 d a g l u (by omega),
    fun u=>gates safe3 d a g l u (by omega),
    fun u=>gates safe4 d a g l u (by omega),
    fun u=>gates safe5 d a g l u (by omega),
    fun u=>gates safe6 d a g l u (by omega),
    fun u=>gates safe7 d a g l u (by omega)⟩

theorem gain (l : 0≤τ) (h : 576*(q-w)+2016*(27-p-q-w)≤b*(q-p))
    (d : ξ-α=((q:Rat)-w)*τ) (u : β-η=((q:Rat)-p)*τ) :
    576*ξ+beam b c r η+2016*(weight p q w*τ)≤576*α+beam b c r β := by
  have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h) l
  have :=congrArg (fun t=>(b:Rat)*t) u
  unfold beam weight;grind
end E612.Dune
