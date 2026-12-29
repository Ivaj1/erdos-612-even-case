import SillFinal
namespace E612.Wisp
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

abbrev Site := Rat → Rat → Prop
abbrev Link := Rat → Rat → Rat → Rat → Rat → Prop
abbrev Gauge := Rat → Rat → Rat
abbrev Bound := Rat → Rat → Rat → Rat

inductive Chain (S : Site) (E : Link) : Rat → Rat → Rat → Rat → Rat → Prop where
| step {x y u v t : Rat} (a : S x y) (b : S u v) (e : E x y u v t) : Chain S E x y u v t
| join {x y u v l h t s : Rat} (a : Chain S E x y u v t) (b : Chain S E u v l h s) :
    Chain S E x y l h (t+s)

structure PairRule (S : Site) (E : Link) (F : Gauge) (P Q : Bound) (M : Rat) : Prop where
  entry : ∀ {x y z}, S x y → 0≤z → F x y≤z → F x y≤P z x y
  direct : ∀ {x y}, S x y → Q 0 x y≤M
  exit : ∀ {x y z}, S x y → 0≤z → 0≤Q z x y
  budget : ∀ {x y z}, S x y → 0≤z → F x y=z → P z x y+Q z x y≤M+z
  localStep : ∀ {x y u v t z}, S x y → S u v → E x y u v t → 0≤z →
    F x y≤z → F u v≤z →
    t+F u v-F x y≤P z u v-P z x y ∧ t≤Q z x y-Q z u v

variable {S : Site} {E : Link} {F0 : Gauge} {P Q : Bound}
def Covered (F : Gauge) (P Q : Bound) (ξ η α β τ ζ : Rat) :=
  τ+F α β-F ξ η≤P ζ α β-P ζ ξ η ∧ τ≤Q ζ ξ η-Q ζ α β

def Mark (F : Gauge) (P Q : Bound) (M ξ η α β τ : Rat) :=
  ∃ ζ, 0≤ζ ∧ F ξ η≤ζ ∧ F α β≤ζ ∧
    (∀ δ, ζ≤δ → Covered F P Q ξ η α β τ δ) ∧
    (ζ=0 ∨ τ+P ζ ξ η-F ξ η+Q ζ α β≤M)

theorem basic (h : PairRule S E F0 P Q κ) (a : S ξ η) (b : S α β) (e : E ξ η α β τ) :
    Mark F0 P Q κ ξ η α β τ := by
  let z:=max 0 (max (F0 ξ η) (F0 α β))
  have g : 0≤z ∧ F0 ξ η≤z ∧ F0 α β≤z ∧ (z=0 ∨ z=F0 ξ η ∨ z=F0 α β) := by
    unfold z;simp only [Rat.max_def];grind
  refine ⟨z,g.1,g.2.1,g.2.2.1,fun δ i=>h.localStep a b e (by grind) (by grind) (by grind),?_⟩
  have t:=h.localStep a b e g.1 g.2.1 g.2.2.1
  rcases g.2.2.2 with i|i|i
  · exact Or.inl i
  · have :=h.budget a g.1 i.symm;right;grind
  have :=h.budget b g.1 i.symm;right;grind

theorem join (a : Mark F0 P Q κ ξ η α β i) (b : Mark F0 P Q κ α β μ ν j) :
    Mark F0 P Q κ ξ η μ ν (i+j) := by
  obtain ⟨x,u,v,w,l,m⟩:=a
  obtain ⟨y,e,f,g,r,t⟩:=b
  by_cases c : y≤x
  · refine ⟨x,u,v,by grind,?_,?_⟩
    · intro δ d;have :=l δ d;have :=r δ (by grind);unfold Covered at *;grind
    have :=(r x c).2;grind
  refine ⟨y,e,by grind,g,?_,?_⟩
  · intro δ d;have :=l δ (by grind);have :=r δ d;unfold Covered at *;grind
  have :=(l y (by grind)).1;grind

theorem peak (h : PairRule S E F0 P Q κ) (s : Chain S E ξ η α β τ) :
    S ξ η ∧ S α β ∧ Mark F0 P Q κ ξ η α β τ := by
  induction s with
  | step a b e => exact ⟨a,b,basic h a b e⟩
  | join _ _ a b => exact ⟨a.1,b.2.1,join a.2.2 b.2.2⟩

theorem transport (h : PairRule S E F0 P Q κ) (s : Chain S E ξ η α β τ) : τ≤κ := by
  obtain ⟨a,b,z,i,j,k,l,m⟩:=peak h s
  have :=h.entry a i j;have :=h.exit b i
  rcases m with e|e
  · have :=h.direct a;have :=(l 0 (by grind)).2;grind
  grind
end E612.Wisp
