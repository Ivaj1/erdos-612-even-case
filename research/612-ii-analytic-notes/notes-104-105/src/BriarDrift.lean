import BriarShape
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t x y z u v w p q h f g s b c : Int} {i k n j m : Nat}
variable {H L A X : Seq}

theorem leap (rk : 2≤r) (bb : 0≤b) (pf : 1≤f) (ph : 1≤h) (pp : 1≤p)
    (in₁ : r*(q-g)≤h-f-2) (in₂ : r*(f-p)≤h-q-2)
    (dom : b≤q-p-h) :
    2≤p ∧ b+2≤q-h ∧ b+3≤g-f := by
  have l : f<p := by
    by_cases z : p≤f
    · have := Int.mul_nonneg (show 0≤r by omega) (show 0≤f-p by omega);omega
    omega
  by_cases v : g-f≤b+2
  · by_cases e : q<g
    · omega
    have :=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤q-g by omega)
    grind
  omega

theorem leaps (a : Fit r d H L A X k) (len : i+4≤k)
    (bb : 0≤b) (l : b≤H i-L i-L (i+1)) (v : b≤H (i+3)-L (i+3)-L (i+4)) :
    2≤L i ∧ 2≤L (i+4) ∧ r+b+3≤X i ∧ r+b+3≤X (i+4) ∧
    2*b+5≤X i-X (i+3) ∧ 2*b+5≤X (i+4)-X (i+1) := by
  have b₁:=a.odd i (by omega)
  have b₂:=a.even i (by omega)
  have b₃:=a.odd (i+1) (by omega)
  have b₄:=a.even (i+1) (by omega)
  have b₅:=a.odd (i+2) (by omega)
  have b₆:=a.even (i+2) (by omega)
  have b₇:=a.odd (i+3) (by omega)
  have u:=a.pos (i+1) (by omega)
  have w:=a.pos (i+2) (by omega)
  have l₁:=across b₁ b₂ b₃ (a.neg i (by omega)) (a.pos i (by omega)) u
    (a.neg (i+2) (by omega))
  have l₂:=across b₅ b₆ b₇ (a.neg (i+2) (by omega)) w (a.pos (i+3) len) (a.neg (i+4) len)
  have h:=leap a.rank bb (a.hi (i+1) (by omega)) (a.lo (i+1) (by omega)) (a.lo i (by omega)) l₁.1 l₁.2 l
  have j:=leap a.rank bb (a.hi (i+2) (by omega)) (a.lo (i+3) (by omega)) (a.lo (i+4) len) l₂.2 l₂.1 (by omega)
  have c:=Int.mul_le_mul_of_nonneg_left (a.hi (i+1) (by omega)) (show 0≤r by have :=a.rank;omega)
  have e:=Int.mul_le_mul_of_nonneg_left (a.hi (i+2) (by omega)) (show 0≤r by have :=a.rank;omega)
  rw [Int.mul_one] at c e
  rw [show i+1+1=i+2 by omega] at b₃ b₄
  rw [show i+2+1=i+3 by omega] at b₅ b₆
  rw [show i+3+1=i+4 by omega] at b₇
  omega
end E612.Briar
