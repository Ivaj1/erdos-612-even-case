import TideSecondPay
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

def left (ρ ξ η : Rat) (p q : Int) := ((q:Rat)-p)*ξ≤p*((2*(q:Rat)-27)*ρ+η)

structure Kind (p q w : Int) : Prop where
  hp : 1≤p
  hw : 1≤w
  hq : 14≤q
  loss : p+q+w≤26

theorem Kind.facts (a : Kind p q w) :
    0<q-w ∧ 0<q-p ∧ 0<27-p-q-w ∧ 2*(27-p-q-w)≤(q-w)+(q-p) := by
  obtain ⟨_,_,_,_⟩:=a;omega

theorem shifted (s : Step r L x y z R p q w) (g : 14≤q) :
    (q-p)*(x-3)≤p*((2*q-27)*(r+2)+(L-3)) := by
  have t:=s.triple;have u:=s.left;have a:=s.first;have b:=s.hp
  have e : (q-p)*x≤p*((2*q-27)*r+9-p+L) := by
    have :=congrArg (fun z => p*z) t
    have :=congrArg (fun z => p*z) u
    grind
  have f : 0≤(p-6)*(p-7) := by
    by_cases h : p≤6
    · have :=Int.mul_nonneg (by omega : 0≤6-p) (by omega : 0≤7-p);grind
    exact Int.mul_nonneg (by omega) (by omega)
  have :=Int.mul_nonneg (by omega : 0≤q-14) (by omega : 0≤4*p+3)
  grind

theorem leftPay (s : Step r L x y z R p q w) (g : 14≤q) :
    left ((r:Rat)+2) ((x:Rat)-3) ((L:Rat)-3) p q := by
  have :=Rat.intCast_le_intCast.mpr (shifted s g)
  unfold left;grind

theorem sharpWindow : Window 53 1 56 1372 8 43 7 14 1 := by
  apply Tide.useFit (by decide);unfold sector Shore.fit;decide +kernel

theorem sharp {a b : Rat} (h : ∀ r L x y z R p q w, Window r L x y z R p q w →
    p+q+w≤26 → L≤x → z≤R → left ((r:Rat)+b) ((x:Rat)-a) ((L:Rat)-a) p q) :
    2≤b := by
  have t:=h _ _ _ _ _ _ _ _ _ sharpWindow (by decide) (by decide) (by decide)
  unfold left at t
  grind

end E612.Sea
