import FlintLink
namespace E612.Flint
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

structure Prices where
  deviation : Rat → Rat → Rat
  left : Rat → Rat → Rat
  right : Rat → Rat → Rat
  cap : Rat → Rat

def plane (r x L : Int) := (phi r x L:Rat)/2945
def meet (x L p q w z R : Int) : Rat :=
  15*((L:Rat)+((q:Rat)-p)*Sea.slice (x-L) (z-R))

def small (r : Int) (θ : Rat) := -10*(r:Rat)≤θ
def allowed (T : Prices) (ξ η θ : Rat) := T.deviation ξ η≤θ
def both (T : Prices) (ξ η α β τ θ : Rat) :=
  τ+η-β≤T.left θ α-T.left θ ξ ∧ τ≤T.right θ ξ-T.right θ α
def localPay (r : Int) (T : Prices) (ξ η α β τ : Rat) :=
  ∀ θ, small r θ → allowed T ξ η θ → allowed T α β θ → both T ξ η α β τ θ

structure Rule (r : Int) (T : Prices) : Prop where
  amount : ∀ {x L b θ}, openKey r x L b → small r θ → allowed T (x-L:Int) (plane r x L) θ →
    T.cap θ≤T.left θ (x-L:Int)+plane r x L+37*(b:Rat)/2
  direct : ∀ {x L b}, openKey r x L b →
    T.right (-10*(r:Rat)) (x-L:Int)≤2*r
  endPay : ∀ {ξ θ : Rat}, 0≤ξ → 2*ξ≤17*r → small r θ → 0≤T.right θ ξ
  budget : ∀ {ξ η θ : Rat}, 0≤ξ → 2*ξ≤17*r → small r θ → T.deviation ξ η=θ →
    T.left θ ξ+η+T.right θ ξ≤T.cap θ
  step : ∀ {L x y z R p q w}, band r x L → band r R z → Window r L x y z R p q w →
    localPay r T (x-L:Int) (plane r x L) (R-z:Int) (plane r R z) (-37*((p+q+w-27:Int):Rat))
  final : ∀ {L x y z R p q w}, band r x L → R≤z → Window r L x y z R p q w → p+q+w≤26 →
    localPay r T (x-L:Int) (plane r x L) 0 (meet x L p q w z R) (37*Sea.bill (x-L) (z-R) (p+q+w-27)/2)

def mark (r : Int) (T : Prices) (ξ η α β τ : Rat) :=
  ∃ ζ, small r ζ ∧ allowed T ξ η ζ ∧ allowed T α β ζ ∧
    (∀ δ, ζ≤δ → both T ξ η α β τ δ) ∧
    (ζ= -10*(r:Rat) ∨ τ+T.left ζ ξ+η+T.right ζ α≤T.cap ζ)

variable {T : Prices}
theorem atomic (h : Rule r T) (a : 0≤ξ) (b : 2*ξ≤17*r) (c : 0≤α) (d : 2*α≤17*r)
    (u : localPay r T ξ η α β τ) : mark r T ξ η α β τ := by
  let z:=max (-10*(r:Rat)) (max (T.deviation ξ η) (T.deviation α β))
  have g : small r z ∧ allowed T ξ η z ∧ allowed T α β z ∧
      (z= -10*(r:Rat) ∨ z=T.deviation ξ η ∨ z=T.deviation α β) := by
    unfold small allowed z;simp only [Rat.max_def];grind
  refine ⟨z,g.1,g.2.1,g.2.2.1,?_,?_⟩
  · intro δ i
    unfold small allowed at *
    exact u δ (by unfold small;grind) (by unfold allowed;grind) (by unfold allowed;grind)
  have :=u z g.1 g.2.1 g.2.2.1
  unfold both at this
  rcases g.2.2.2 with i|i|i
  · exact Or.inl i
  · have :=h.budget a b g.1 i.symm;right;grind
  have :=h.budget c d g.1 i.symm;right;grind

theorem join (a : mark r T ξ η α β i) (b : mark r T α β μ ν j) :
    mark r T ξ η μ ν (i+j) := by
  obtain ⟨x,u,v,w,l,m⟩:=a
  obtain ⟨y,e,f,g,r,t⟩:=b
  unfold allowed at *
  by_cases c : y≤x
  · refine ⟨x,u,v,by unfold allowed;grind,?_,?_⟩
    · intro δ d;have :=l δ d;have :=r δ (by grind);unfold both at *;grind
    have :=(r x c).2;grind
  refine ⟨y,e,by unfold allowed;grind,g,?_,?_⟩
  · intro δ d;have :=l δ (by grind);have :=r δ d;unfold both at *;grind
  have :=(l y (by grind)).1;grind
end E612.Flint
