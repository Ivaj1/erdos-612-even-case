import BeachEnergy
namespace E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}
variable {n₀ v₀ h₀ h k l o s u : Int}

def fZero (L x z R : Int) := max 0 (max (z-L) (x-R))
def fOne (m h L x z R : Int) := max (max (x-m) (z-m)) (2*m+h-L-R)
def fTwo (m h L x z R : Int) := max (x+z-2*m) (max (m+h-L) (m+h-R))

def phases (m h L x z R n b : Int) :=
  ∀ j : Int,
    (n=3*j → fZero L x z R+j*h≤b) ∧
    (n=3*j+1 → fOne m h L x z R+j*h≤b) ∧
    (n=3*j+2 → fTwo m h L x z R+j*h≤b)

theorem viaHop (e : phases o h f g z R n₀ b) :
    phases o h L x z R n₀ (hop L x f g+b) := by
  intro i;rcases e i with ⟨a,p,z₀⟩
  unfold hop;refine ⟨fun q=>?_,fun q=>?_,fun q=>?_⟩
  · have :=a q;unfold fZero at *;omega
  · have :=p q;unfold fOne at *;omega
  · have :=z₀ q;unfold fTwo at *;omega

theorem viaRead (e : phases o h x y z R n₀ b) (p : 3*o+h≤L+x+y) :
    phases o h L x z R (n₀+1) (x-o+b) := by
  intro i;refine ⟨fun q=>?_,fun q=>?_,fun q=>?_⟩
  · have a:=(e (i-1)).2.2 (by omega)
    rw [Int.sub_mul,Int.one_mul] at a
    unfold fTwo at a;unfold fZero;omega
  · have a:=(e i).1 (by omega)
    unfold fZero at a;unfold fOne;omega
  · have a:=(e i).2.1 (by omega)
    unfold fOne at a;unfold fTwo;omega

theorem chain (a : 1≤t) (hk : 0≤k) (u : Route r t k L x z R n₀ b)
    (g : k*(h-1)+spread t L x z R n₀ b<core r t L x) :
    phases (t*r) (h-t) L x z R n₀ b := by
  induction u with
  | nil =>
    intro j
    refine ⟨fun q=>?_,fun q=>by omega,fun q=>by omega⟩
    rw [show j=0 by omega];simp [fZero]
  | @walk L x f g₁ z R n e _ ih =>
    have :=transfer r t L x f g₁
    have j:=add t L x f g₁ z R 0 n (hop L x f g₁) e
    rw [Int.zero_add] at j
    exact viaHop (ih (by omega))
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
    exact viaRead (ih (by omega)) (by have :=widthSum r t;omega)

theorem unconditional (u : Route r t k L x z R n₀ b) :
    phases (t*r) (1-t) L x z R n₀ b := by
  induction u with
  | nil =>
    intro j
    refine ⟨fun q=>?_,fun q=>by omega,fun q=>by omega⟩
    rw [show j=0 by omega];simp [fZero]
  | walk _ ih => exact viaHop ih
  | read _ _ _ _ ih => exact viaRead ih (by have :=widthSum r t;omega)
end E612.Beach
