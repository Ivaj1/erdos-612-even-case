import SpumeWalk
namespace E612.Spume
open Shoal Breaker
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def top0 (r b : Int) := 100*r+50*b
def bot1 (r b : Int) := 233*r-340*b-4600
def top1 (r b : Int) := 142*r+131*b+2000
def bot2 (r b : Int) := 301*r-314*b-4400
def top2 (r b : Int) := 216*r+37*b+700
def bot3 (r b : Int) := 464*r-448*b-6000
def top3 (r b : Int) := 314*r+68*b+1100

def rangeOK (r b : Int) := 300≤r ∧ 19*r-900<100*b ∧ 100*b≤33*r-1000

def band (r b D s : Int) :=
  100*D≤top0 r b ∨
  (bot1 r b≤100*(D-s) ∧ 100*D≤top1 r b) ∨
  (bot2 r b≤100*(D-s) ∧ 100*D≤top2 r b) ∨
  (bot3 r b≤100*(D-s) ∧ 100*D≤top3 r b)

theorem inBand (s : Step r L x y z R p q w) (a : L≤x) (g : p+q+w≤26)
    (hr : rangeOK r b) (k : level5 r b≤12*(x+2*L)) :
    band r b (x-L) (2*q-p-w) ∧ p+q+w=26 ∧ 19≤2*q-p-w := by
  unfold rangeOK at hr;unfold level5 at k
  obtain ⟨j,f⟩:=forms s a g hr.1 (by omega)
  have :=s.left;have :=s.first;have :=s.triple;have :=s.last
  have shape : (q=15 ∧ p=6 ∧ w=5) ∨ (q=15 ∧ p=7 ∧ w=4) ∨
     (q=16 ∧ p=5 ∧ w=5) ∨ (q=16 ∧ p=6 ∧ w=4) ∨ (q=16 ∧ p=7 ∧ w=3) ∨
     (q=17 ∧ p=5 ∧ w=4) ∨ (q=18 ∧ p=4 ∧ w=4) := by omega
  refine ⟨?_,j,by omega⟩
  clear f j
  unfold band top0 bot1 top1 bot2 top2 bot3 top3
  rcases shape with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · left;omega
  · right;right;left;omega
  · left;omega
  · right;left;omega
  · right;right;right;omega
  · left;omega
  · left;omega
end E612.Spume
