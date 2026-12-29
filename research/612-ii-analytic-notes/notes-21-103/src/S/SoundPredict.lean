import SoundWords
namespace E612.Sound
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


variable {G T P Q : Rat → Rat}

def Estimate (r : Int) (ξ η μ ν κ : Rat) (G T : Rat → Rat) : Prop :=
  ∀ α β i j, Track r ξ η α β i → Track r α β μ ν j → i+j=κ →
    G i≤α ∧ T i≤β

def Improve (r : Int) (κ : Rat) (G T P Q : Rat → Rat) : Prop :=
  ∀ p q w i j τ, Kind p q w → 0≤τ → 0≤i → j≤κ → j-i=price p q w*τ →
  top r p q w (G i) (T i) → bottom r p q w (G j) →
  P j-P i≤drift p q w*τ ∧ Q i-Q j≤slope p q w*τ

theorem initial : Estimate r ξ η μ ν κ (fun _ => ξ) (fun _ => 0) := by
  intro α β i j a b e
  have :=span a;grind

theorem part (f : Estimate r ξ η μ ν κ G T) (g : Improve r κ G T P Q)
    (a : Track r ξ η α β i) (s : Track r α β ι δ τ)
    (b : Track r ι δ μ ν j) (e : i+τ+j=κ) :
    P (i+τ)-P i≤ι-α ∧ Q i-Q (i+τ)≤β-δ := by
  induction s generalizing i j with
  | rest => rw [Rat.add_zero];grind
  | @pay p q w A B C D t s =>
    have h:=f _ _ _ _ a (.join (.pay s) b) (by grind)
    have h' :=f _ _ _ _ (.join a (.pay s)) b e
    have d:=Rat.le_of_lt (signs s.kind).1
    have l:=(span a).2.2.2;have r0:=(span b).2.2.2
    have c : top r p q w (G i) (T i) := by
      have :=s.left
      have :=Rat.mul_le_mul_of_nonneg_left (show G i+10*T i≤A+10*B by grind) d
      unfold top at *;grind
    have m : bottom r p q w (G (i+price p q w*t)) := by
      have :=s.right
      have :=Rat.mul_le_mul_of_nonneg_left
        (show G (i+price p q w*t)+((q:Rat)-w)≤C+((q:Rat)-w) by grind) d
      unfold bottom at *;grind
    have :=g _ _ _ i (i+price p q w*t) t s.kind s.duration l (by grind) (by grind) c m
    have :=s.up;have :=s.down;grind
  | @join A B C D E F t u a0 b0 ih1 ih2 =>
    have h:=ih1 a (.join b0 b) (by grind)
    have h':=ih2 (.join a a0) b (by grind)
    rw [←Rat.add_assoc];grind

theorem improve (f : Estimate r ξ η μ ν κ G T) (g : Improve r κ G T P Q)
    (d : P 0≤ξ) (v : Q κ≤ν) : Estimate r ξ η μ ν κ P Q := by
  intro α β i j a b e
  have h:=part f g (.rest (by grind : ξ≤ξ) (by grind : η≤η) (by have :=span a;grind)) a b (by grind)
  have t:=part f g a b (.rest (by grind : μ≤μ) (by grind : ν≤ν) (span b).2.2.1) (by grind)
  rw [Rat.zero_add] at h
  rw [e] at t
  grind

theorem check (s : Track r ξ η μ ν κ) (f : Estimate r ξ η μ ν κ G T) :
    T 0≤η ∧ G κ≤μ := by
  have h:=span s
  have :=f _ _ _ _ (.rest (by grind : ξ≤ξ) (by grind : η≤η) (by grind)) s (by grind)
  have :=f _ _ _ _ s (.rest (by grind : μ≤μ) (by grind : ν≤ν) (by grind)) (by grind)
  grind
end E612.Sound
