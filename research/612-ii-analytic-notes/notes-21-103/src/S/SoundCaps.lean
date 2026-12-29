import SoundPredict
namespace E612.Sound
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def link (r : Int) (ξ κ : Rat) (p q w : Int) (a b k : Rat) :=
  gap p q w*(ξ+b+κ*k)≤a*rock r q

def room (p q w : Int) (a b k : Rat) :=
  gap p q w*(12+k/2)≤a*(2*(q:Rat)-27) ∨
  gap p q w*(1001+b+71*(k/2))≤a*rock 80 q

theorem limit (h : Kind p q w) (g : 80≤r) (i : ξ=12*(r:Rat)+41)
    (j : (r:Rat)-9≤2*κ) (v : 0≤φ) (u : link r ξ κ p q w α β φ) :
    room p q w α β φ := by
  by_cases a : gap p q w*(12+φ/2)≤α*(2*(q:Rat)-27)
  · exact Or.inl a
  right
  have b : α*(2*(q:Rat)-27)≤gap p q w*(12+φ/2) := by grind
  have :=Rat.mul_le_mul_of_nonneg_right b
    (by have :=Rat.intCast_le_intCast.mpr g;grind : 0≤(r:Rat)-80)
  have :=Rat.mul_le_mul_of_nonneg_right j (Rat.mul_nonneg (Rat.le_of_lt (signs h).1) v)
  have :=congrArg (fun z => gap p q w*z) i
  have :=Rat.div_mul_cancel (a:=φ) (b:=2) (by decide)
  have :=congrArg (fun z => gap p q w*z*((r:Rat)-9)) this
  unfold link rock at *
  grind

structure Profile where
  G : Rat → Rat
  T : Rat → Rat
  g0 : G 0=0
  t1 : T 1=0
  g : ∀ i, 0≤i → i≤1 → 0≤G i
  t : ∀ i, 0≤i → i≤1 → 0≤T i

def empty : Profile :=
  ⟨fun _ => 0,fun _ => 0,rfl,rfl,by intros;grind,by intros;grind⟩

def G (ξ κ : Rat) (P : Profile) (j : Rat) := ξ+κ*P.G (j/κ)
def T (κ : Rat) (P : Profile) (j : Rat) := κ*P.T (j/κ)

def Next (P Q : Profile) :=
  ∀ p q w i j τ, Kind p q w → 0≤τ → 0≤i → j≤1 → j-i=price p q w*τ →
  room p q w (11*(p:Rat)) 0 (P.G i+10*P.T i) →
  room p q w ((p:Rat)+10*w) ((q:Rat)-w) (P.G j) →
  Q.G j-Q.G i≤drift p q w*τ ∧ Q.T i-Q.T j≤slope p q w*τ

theorem units (h : 0<κ) (a : 0≤i) (b : j≤κ) (c : j-i=price p q w*τ)
    (u : Kind p q w) (v : 0≤τ) :
    0≤i/κ ∧ i/κ≤1 ∧ 0≤j/κ ∧ j/κ≤1 ∧ 0≤τ/κ ∧ j/κ-i/κ=price p q w*(τ/κ) := by
  have :=Rat.mul_nonneg (Rat.le_of_lt (signs u).2.1) v
  obtain ⟨c1,c2,c3⟩:=portion h a (by grind)
  obtain ⟨d1,d2,d3⟩:=portion h (by grind) b
  have e:=Rat.div_mul_cancel (a:=τ) (b:=κ) (by grind)
  have f:=congrArg (fun t => price p q w*t) e
  have eq : κ*(j/κ-i/κ)=κ*(price p q w*(τ/κ)) := by grind
  exact ⟨c1,c2,d1,d2,Rat.le_of_mul_le_mul_left (by grind) h,
    Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by grind) h) (Rat.le_of_mul_le_mul_left (by grind) h)⟩
end E612.Sound
