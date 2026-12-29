import SpumeTop
namespace E612.Spume
open Shoal Breaker
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem outLayer (s : Step r L x y z R p q w) (g : 28≤p+q+w)
    (hr : 300≤r) (k : 10*x≤121*r) :
    raised r x L≤raised r R z+60060*(16*(p+q+w-27)) := by
  have t:=s.left;have a:=s.last;have f:=s.triple;have h:=s.hw;have hp:=s.hp;have b:=s.right
  have d:=Hill.low s
  have p5 : fifth r x L≤fifth r R z+60060*(16*(p+q+w-27)) := by
    clear s f a k hr
    unfold fifth
    rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ 14≤q by omega)
      with et|et|et|et|et|et|et|et <;> omega
  by_cases e : p=15 ∧ q=12 ∧ w=1
  · obtain ⟨rfl,rfl,rfl⟩:=e
    have m : 45*r<4*x := by
      by_cases h : 4*x≤45*r
      · have :=Lake.line s (by omega) (by omega) (by omega) (by decide : (1:Int)≤4) h;omega
      omega
    have :=show 10*value r x L≤fifth r x L by unfold value Breaker.one fifth;omega
    unfold raised;omega
  have l : q=11 → w=1 → p≠17 := by
    intro c b j;subst q;subst w;subst p
    have :=Lake.line s (by omega) (by omega) (by omega) (by decide : (1:Int)≤10) k;omega
  have o : Breaker.four p q w (16*(p+q+w-27)) := by
    clear s p5 t a f b k hr
    unfold Breaker.four
    by_cases v : q=11
    · by_cases c : w=1
      · have :=l v c;omega
      omega
    by_cases v : q=12
    · by_cases c : w=1 <;> omega
    rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=13 ∨ 14≤q by omega)
      with et|et|et|et|et|et <;> omega
  have y0 : value r x L≤value r R z+6006*(16*(p+q+w-27)) := by
    clear s e a f d l p5 hr k hp h
    unfold Breaker.four at o;unfold value plane Breaker.three Breaker.two Breaker.one;omega
  clear s e a f d l t b o hr k hp h
  unfold raised;omega
end E612.Spume
