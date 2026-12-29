import BirchShift
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}

theorem deposit (hr : 2≤r) (hk : k≤2*r)
    (np : 0≤p) (nx : 0≤x) (ny : 0≤y) (nz : 0≤z) (nw : 0≤w) :
    (2*r-1)*(x+y+z)≤fund r k p x y z w := by
  have :=Int.mul_nonneg (show 0≤2*r-k by omega) (show 0≤p+w+y by omega)
  unfold fund;grind

theorem coupon (hr : 3≤r) (ht : t≤r+2) (h : Local r t X Y Z)
    (np : 0≤p) (nx : 0≤x) (ny : 0≤y) (nz : 0≤z) (nw : 0≤w) :
    funded r X Y Z p x y z w ↔
    (0<err r X Y Z → 0<x+y+z ∨ err r X Y Z≤(2*r-Y.k)*(p+w)) := by
  have g:=h.gY.2.2.2.2.1
  have a:=deposit (by omega) g np nx ny nz nw
  have b:=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤x+y+z by omega)
  unfold funded
  by_cases j : 1≤x+y+z
  · have :=Int.mul_le_mul_of_nonneg_left j (show 0≤2*r-1 by omega)
    rw [Int.mul_one] at this
    by_cases y₀ : 0<err r X Y Z
    · have :=smallGap hr ht h y₀;omega
    omega
  have :=h.gY.2.2.2.2.2.1
  have :=Int.mul_nonneg (show 0≤2*r-Y.k by omega) (show 0≤p+w by omega)
  unfold fund
  rw [show x=0 by omega,show y=0 by omega,show z=0 by omega]
  simp only [Int.add_zero,Int.mul_zero];omega

theorem oneCoin (hr : 3≤r) (ht : t≤r+2) (h : Local r t X Y Z)
    (l : Y.k≤r) (np : 0≤p) (nx : 0≤x) (ny : 0≤y) (nz : 0≤z) (nw : 0≤w) :
    funded r X Y Z p x y z w ↔ (0<err r X Y Z → 1≤p+x+y+z+w) := by
  rw [coupon hr ht h np nx ny nz nw]
  by_cases h₀ : 1≤p+w
  · have :=Int.mul_le_mul_of_nonneg_left h₀ (show 0≤2*r-Y.k by omega)
    rw [Int.mul_one] at this
    by_cases e : 0<err r X Y Z
    · have :=lowOne (by omega) ht h l e;omega
    omega
  rw [show p+w=0 by omega,Int.mul_zero];omega
end E612.Birch
