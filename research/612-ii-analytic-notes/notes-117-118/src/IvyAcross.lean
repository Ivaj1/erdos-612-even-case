import IvyTilt
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem forward (u : Pair T Q a b h g p q) (hv : 1≤v)
    (z0 : a+v-q=z) (h0 : h≤a) (pq : p≤q) (k0 : Q<p) :
    phi z g-phi a h+lossAt h g ≤ 2*coeff T Q*(q-Q) := by
  have v0:=u.turn;have v1:=u.widths
  have id : 2*coeff T Q*(q-Q) - ((g*g-2*z*g)-(h*h-2*a*h))
    = 2*(coeff T Q*(p-Q)-(p-1)*h) + 2*(b-1)*(h-g)
        + 2*(v-1)*g + (h-g)*(2*T-h-g) := by
    rw [←z0, show a=T*Q+q+g-b by omega, show q=p+h-g by omega]
    unfold coeff;grind
  have t0:=u.base;have x:=u.key;have hh:=u.maxh; have gg:=u.maxg
  have a0 : p-1≤Q*(p-Q) := by
    have :=Int.mul_le_mul_of_nonneg_right (show 1≤p-Q by omega) (show 0≤Q-1 by omega)
    grind
  have f : T≤coeff T Q*(p-Q)-(p-1)*h := by
    have :=Int.mul_le_mul_of_nonneg_left a0 (show 0≤T by omega)
    have :=Int.mul_le_mul_of_nonneg_left hh (show 0≤p-1 by omega)
    have :=Int.mul_le_mul_of_nonneg_left (show 1≤p-Q by omega) (show 0≤T by omega)
    unfold coeff;grind
  have :=Int.mul_nonneg (show 0≤b-1 by have :=u.by';omega) (show 0≤h-g by omega)
  have :=Int.mul_nonneg (show 0≤v-1 by omega) u.tail
  have :=Int.mul_nonneg (show 0≤h-g by omega) (show 0≤2*T-h-g by omega)
  have :=(ceilingLoss u).2
  have : phi z g≤g*g-2*z*g:=cap
  rw [full h0]
  grind

theorem transport (u : Pair T Q a b h g p q) (hv : 1≤v)
    (hz : 0≤z) (z0 : a+v-q=z) :
    phi z g-phi a h+lossAt h g ≤ 2*coeff T Q*(q-Q) := by
  by_cases l : q≤Q
  · obtain ⟨c,d⟩:=threshold u l
    exact paid u hv z0 d (by omega)
  have i:=u.ph;have k:=u.qg;have e:=u.turn;have a0:=u.ax
  by_cases x0 : a≤h
  · exact budget u (by omega) (diagonal (by omega) (by omega) u.tail x0 (by omega)
      (by omega) (by omega))
  by_cases p0 : p≤Q+1
  · exact paid u hv z0 (by omega) (.inr ⟨by omega,p0⟩)
  by_cases pq : p≤q
  · exact forward u hv z0 (by omega) pq (by omega)
  have z1 := horizontal (a:=a) (b:=z) (j:=q-1) (by omega) (by omega) u.head
    (by omega) (by omega)
  have :=antiH (a:=z) (show h≤g by omega)
  exact budget u (by omega) (by omega)
end E612.Ivy
