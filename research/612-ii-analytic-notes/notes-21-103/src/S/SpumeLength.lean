import SpumeBands
namespace E612.Spume
open Shoal Breaker
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def piece (l h d : Int) := max 0 (min h (100*d)-l)
def count (r b d : Int) := piece 0 (top0 r b) d+
    piece (bot1 r b) (top1 r b) d+piece (bot2 r b) (top2 r b) d+
    piece (bot3 r b) (top3 r b) d

theorem pieceBound (l h d : Int) :
    0≤piece l h d ∧ piece l h d≤max 0 (h-l) := by unfold piece;omega

theorem costBound (g : rangeOK r b) (d : Int) :
    0≤count r b d ∧ count r b d≤950*b := by
  have :=pieceBound 0 (top0 r b) d
  have :=pieceBound (bot1 r b) (top1 r b) d
  have :=pieceBound (bot2 r b) (top2 r b) d
  have :=pieceBound (bot3 r b) (top3 r b) d
  unfold count
  unfold rangeOK at g
  unfold top0 bot1 top1 bot2 top2 bot3 top3 at *
  omega

theorem countLess (r b : Int) (v : d≤D) :
    count r b d≤count r b D := by
  have f : ∀ l h : Int, piece l h d≤piece l h D := by intros;unfold piece;omega
  unfold count
  have :=f 0 (top0 r b)
  have :=f (bot1 r b) (top1 r b)
  have :=f (bot2 r b) (top2 r b)
  have :=f (bot3 r b) (top3 r b)
  omega

theorem countMove (j : band r b D s) (h : 0≤d) (v : d≤D-s) (i : 19≤s) :
    1900+count r b d≤count r b D := by
  have f : ∀ l h : Int, piece l h d≤piece l h D := by intros;unfold piece;omega
  have g : ∀ l h : Int, l≤100*(D-s) → 100*D≤h → 1900+piece l h d≤piece l h D := by
    intros;unfold piece;omega
  unfold count
  have :=f 0 (top0 r b)
  have :=f (bot1 r b) (top1 r b)
  have :=f (bot2 r b) (top2 r b)
  have :=f (bot3 r b) (top3 r b)
  rcases j with e|e|e|e
  · have :=g 0 _ (by omega) e;omega
  · have :=g _ _ e.1 e.2;omega
  · have :=g _ _ e.1 e.2;omega
  have :=g _ _ e.1 e.2;omega

theorem countEnd (j : band r b D s) (v : D≤s) (a : 0≤D) : 100*D≤count r b D := by
  have f : ∀ l h : Int, l≤0 → 100*D≤h → 100*D≤piece l h D := by intros;unfold piece;omega
  unfold count
  have :=pieceBound 0 (top0 r b) D
  have :=pieceBound (bot1 r b) (top1 r b) D
  have :=pieceBound (bot2 r b) (top2 r b) D
  have :=pieceBound (bot3 r b) (top3 r b) D
  rcases j with e|e|e|e
  · have :=f 0 _ (by omega) e;omega
  · have :=f (bot1 r b) _ (by omega) e.2;omega
  · have :=f (bot2 r b) _ (by omega) e.2;omega
  have :=f (bot3 r b) _ (by omega) e.2;omega
end E612.Spume
