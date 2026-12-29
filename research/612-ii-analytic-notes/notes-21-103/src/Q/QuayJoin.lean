import QuayMiddle
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem choose (s : Step r L x y z R p q w) (a : L≤x) (i : outer r x L b)
    (g : p+q+w≤26) (f : 2*q-p-w<19*(27-p-q-w)) (d : Cove.door r x L)
    (v : 703*r-1900≤50*(x+4*L)+275*b) :
    middle r x L b ∨ Cove.high r x L b := by
  obtain ⟨hr,j,c,v0⟩:=i
  by_cases u : 40*(x-L)+9*r≤230*b
  · exact Or.inl ⟨hr,d,u,v⟩
  refine Or.inr ⟨d,?_,v⟩
  rcases v0 with v0|v0
  case inr => exact v0
  obtain ⟨h,hw,hx⟩:=Cove.slow s g a d f
  obtain ⟨_,_,a0,b0,w0⟩:=upperClip s g
  have t:=s.left;have hp:=s.hp;have hL:=h.1
  have e:=(lowTotal s (by omega)).1
  have m:=d.2.2
  have high : 4≤p := by
    by_cases c : 4≤p
    · exact c
    have :=(capR s g).2
    have :=Int.mul_le_mul_of_nonneg_right (by omega : p≤3) (by omega : 0≤r);omega
  unfold coin cut at c
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · by_cases d0 : p≤8
    · have :=Cove.widen s g hL d0 (by decide)
      have :=w0 1 0 8 2 (by decide) (by decide) (by omega) (by omega);omega
    have :=w0 36 78 558 2 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases d0 : p≤6
    · have :=Cove.widen s g hL d0 (by decide);omega
    have :=w0 36 78 486 5 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases d0 : p≤6
    · have :=Cove.widen s g hL d0 (by decide);omega
    have :=w0 36 78 408 7 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases d0 : p≤5
    · have :=Cove.widen s g hL d0 (by decide);omega
    have :=w0 36 78 372 9 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases d0 : p≤4
    · have :=Cove.widen s g hL d0 (by decide);omega
    have :=w0 36 78 336 11 (by decide) (by decide) (by omega) (by omega);omega
  have :=Cove.widen s g hL (by omega : p≤4) (by decide);omega

theorem turnOuter (s : Step r L x y z R p q w) (a : L≤x) (i : outer r x L b)
    (g : p+q+w≤26) (f : 2*q-p-w<19*(27-p-q-w)) : funded r x L b := by
  by_cases d : 5*(x+4*L)<48*r
  · exact upperPay (before s a i g f d)
  have :=(large s a i.2.1 g).2.1
  rcases inside a i (by omega) (by omega) with z|⟨j,l⟩
  · exact Cove.tenPay z
  rcases choose s a i g f j l with z|z
  · exact middlePay z
  exact Cove.highPay z
end E612.Quay
