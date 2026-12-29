import FlintBack
namespace E612.Flint
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def suit (p q w : Int) := 1≤p ∧ 1≤w ∧ 11≤q ∧ p+q+w≤30 ∧
  (q=11 → 29≤p+q+w) ∧ (q≤13 → 28≤p+q+w) ∧ 0<2*q-p-w ∧ 2*q-p-w≤54

theorem short (s : Step r L x y z R p q w) (g : p+q+w≤30) : suit p q w := by
  have :=Hill.low s;have :=s.hp;have :=s.hw;unfold suit;omega

theorem noBump (s : Window r L x y z R p q w) (hr : 10000≤r) (g : p+q+w≤26) :
    adjust r x L=0 ∧ adjust r R z=0 := by
  have :=s.left;have :=s.right;have :=Hill.lowTotal s.toStep (by omega)
  have :=Spire.vanish s (by omega) g;unfold adjust at *;omega

theorem lip (v : 0<adjust r x L) : 11*phi r x L≤2945*(37*(x-L)-54*r) := by
  unfold phi adjust at *;omega

theorem bump (s : Window r L x y z R p q w) (hr : 10000≤r)
    (a : band r x L) (d : band r R z) (g : p+q+w≤30)
    (v : 0<adjust r x L ∨ 0<adjust r R z) :
    27≤p+q+w ∧ phi r x L-phi r R z≤2945*37*(p+q+w-27) := by
  have j : 27≤p+q+w := by
    by_cases b : p+q+w≤26
    · have :=noBump s hr b;omega
    omega
  have t:=s.left;have e:=s.right;have :=s.hp;have :=s.hw;have :=s.hq
  have i:=a.2;have u:=d.2
  have z0 : Basin.paid r x L=0 ∧ Basin.paid r R z=0 := by
    unfold adjust at v;unfold Basin.paid;omega
  have :=g37 s a.1 j hr
  unfold pr at *;omega

theorem fronts (s : Window r L x y z R p q w) (hr : 10000≤r)
    (a : band r x L) (d : band r R z) (g : 0<2*q-p-w) :
    (31≤p+q+w ∧ phi r x L-phi r R z≤2945*(37*(p+q+w-27)-5*(2*q-p-w))) ∨
    suit p q w ∧ ((adjust r x L=0 ∧ adjust r R z=0) ∨
    (27≤p+q+w ∧ phi r x L-phi r R z≤2945*37*(p+q+w-27) ∧
      (11*phi r x L≤2945*(37*(x-L)-54*r) ∨ 11*phi r R z≤2945*(37*(R-z)-54*r)))) := by
  by_cases k : p+q+w≤30
  · right
    refine ⟨short s.toStep k,?_⟩
    by_cases v : 0<adjust r x L ∨ 0<adjust r R z
    · have j:=bump s hr a d k v
      exact Or.inr ⟨j.1,j.2,v.imp lip lip⟩
    left;unfold adjust at *;omega
  exact Or.inl ⟨by omega,(widePay s.toStep a.1 (by unfold larg;omega) (Or.inl g)).2⟩
end E612.Flint
