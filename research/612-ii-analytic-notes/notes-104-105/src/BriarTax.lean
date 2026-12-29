import BriarFlux
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t x y z u v w p q h f g s b c : Int} {i k n j m : Nat}

theorem corner (hr : 2≤r) (lp : 1≤p) (a : r*(f-p)≤h-q-2) :
    q-p-h+f-p ≤ max (q-p-h) 0-1 := by
  by_cases b : q-p-h<0
  · have :=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤p+h-q by omega)
    by_cases z : 0≤q-p-h+f-p
    · have := Int.mul_nonneg (show 0≤r by omega) (show 0≤q-p-h+f-p by omega);grind
    omega
  by_cases b' : p≤f
  · have :=Int.mul_nonneg (show 0≤r by omega) (show 0≤f-p by omega);omega
  omega

def roof (t l v w : Int) :=
  2*t*(v-max (min v l) (min v w)) +
  (max t 0-1)*(max (min v l) (min v w)-min (min v l) (min v w)) -
  min (min v l) (min v w)

theorem leveled {l : Int} (vl : 0≤l) (vv : 0≤v) (vw : 0≤w)
    (le : 0<v → 0<l → q-p-h+y-h≤max (q-p-h) 0-1)
    (ri : 0<v → 0<w → q-p-h+f-p≤max (q-p-h) 0-1)
    (both : 0<v → 0<l → 0<w → y+f+1≤p+h) :
    send y p q h f l v w ≤ roof (q-p-h) l v w := by
  let a:=min v l
  let b:=min v w
  let j:=min a b
  have h₁ : (q-p-h+y-h)*(a-j)≤(max (q-p-h) 0-1)*(a-j) := by
    by_cases e : a=j
    · rw [e,Int.sub_self,Int.mul_zero,Int.mul_zero];omega
    have t : 0<a := by unfold j at e;simp only [a,b] at e ⊢;omega
    apply Int.mul_le_mul_of_nonneg_right (le (by unfold a at t;omega) (by unfold a at t;omega))
    unfold j;omega
  have h₂ : (q-p-h+f-p)*(b-j)≤(max (q-p-h) 0-1)*(b-j) := by
    by_cases e : b=j
    · rw [e,Int.sub_self,Int.mul_zero,Int.mul_zero];omega
    have t : 0<b := by unfold j at e;simp only [a,b] at e ⊢;omega
    apply Int.mul_le_mul_of_nonneg_right (ri (by unfold b at t;omega) (by unfold b at t;omega))
    unfold j;omega
  have h₃ : (y+f-p-h)*j≤ -j := by
    by_cases e : j=0
    · rw [e,Int.mul_zero];omega
    have t : 0<j :=by unfold j a b at e ⊢;omega
    have z:=both (by unfold j a b at t;omega) (by unfold j a b at t;omega)
      (by unfold j a b at t;omega)
    have :=Int.mul_le_mul_of_nonneg_right (show y+f-p-h≤ -1 by omega) (show 0≤j by omega)
    rw [Int.neg_mul,Int.one_mul] at this;exact this
  unfold roof send
  rw [show max (min v l) (min v w)=a+b-j by unfold j a b;omega]
  change 2*(q-p-h)*v+(y-q+p)*a+(f-q+h)*b≤
    2*(q-p-h)*(v-(a+b-j))+(max (q-p-h) 0-1)*(a+b-j-j)-j
  grind only
end E612.Briar
