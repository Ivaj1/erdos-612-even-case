import BeachPhase
namespace E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}
variable {n₀ v₀ h₀ h k l o s u : Int}

def med (x y z : Int) := max (min x y) (max (min x z) (min y z))
def rail (r t h L x : Int) :=
  med 0 (3*x-(3*(t*r)+h-t)) (3*(t*r)+h-t-3*L)

theorem medMove {x' y' z' : Int}
    (v : x≤x'+b) (w : y≤y'+b) (a : z≤z'+b) :
    med x y z≤med y' z' x'+b := by
  have h₁ : min x y≤min y' x'+b := by omega
  have h₂ : min x z≤min z' x'+b := by omega
  have h₃ : min y z≤min y' z'+b := by omega
  unfold med;omega

theorem medMono {x' y' z' : Int}
    (v : x≤x'+b) (w : y≤y'+b) (a : z≤z'+b) :
    med x y z≤med x' y' z'+b := by
  have h₁ : min x y≤min x' y'+b := by omega
  have h₂ : min x z≤min x' z'+b := by omega
  have h₃ : min y z≤min y' z'+b := by omega
  unfold med;omega

theorem railHop (r t h L x f g : Int) :
    rail r t h L x-rail r t h f g≤3*hop L x f g := by
  have a : rail r t h L x≤rail r t h f g+3*hop L x f g := by
    unfold rail hop;apply medMono <;> omega
  omega

theorem railRead (p0 : L+x+y=t*(3*r-1)+p) (m : h≤p) :
    rail r t h L x-rail r t h x y≤3*(x-t*r)+(t-h) := by
  have :=widthSum r t
  have a : rail r t h L x≤rail r t h x y+(3*(x-t*r)+(t-h)) := by
    unfold rail;apply medMove <;> omega
  omega

theorem railRoute (a : 1≤t) (hk : 0≤k) (u : Route r t k L x z R n₀ b)
    (g : k*(h-1)+spread t L x z R n₀ b<core r t L x) :
    rail r t h L x-rail r t h z R≤3*b+(t-h)*n₀ := by
  induction u with
  | nil => simp
  | @walk L x f g₁ z R n e _ ih =>
    have :=transfer r t L x f g₁
    have j:=add t L x f g₁ z R 0 n (hop L x f g₁) e
    rw [Int.zero_add] at j
    have w:=ih (by omega)
    have :=railHop r t h L x f g₁;omega
  | @read L x y z R p n e q f o v ih =>
    have :=turnCost q f a
    have c:=charge a v
    have j:=add t L x x y z R 1 n (x-t*r) e
    rw [Int.add_comm 1 n] at j
    have hp : h≤p := by
      by_cases b : p<h
      · have :=Int.mul_le_mul_of_nonneg_left (show p≤h-1 by omega) hk
        unfold core at g;omega
      omega
    have :=railRead q hp
    have w:=ih (by omega)
    rw [Int.mul_add (t-h),Int.mul_one];omega

theorem obstacle (a : 1≤t) (hk : 0≤k) (s : h<t)
    (g : k*(h-1)+spread t L x z R n₀ b<core r t L x)
    (loss : 3*b+(t-h)*n₀<rail r t h L x-rail r t h z R+(t-h))
    (u : Route r t k L x z R v₀ c) (w : v₀<n₀) : b<c := by
  by_cases y : c≤b
  · have t0:=Int.mul_le_mul_of_nonneg_left (show v₀≤n₀ by omega) (show 0≤2*t-2 by omega)
    have a₁ : k*(h-1)+spread t L x z R v₀ c<core r t L x := by
      unfold spread at *;omega
    have :=railRoute a hk u a₁
    have :=Int.mul_le_mul_of_nonneg_left (show v₀≤n₀-1 by omega) (show 0≤t-h by omega)
    grind
  omega
end E612.Beach
