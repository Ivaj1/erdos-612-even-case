import IvyContact
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def lossAt (h g : Int) := g+max (h-g) (g-h)
def coeff (T Q : Int) := T*(Q+1)

theorem ceilingLoss (u : Pair T Q a b h g p q) :
    0≤lossAt h g ∧ lossAt h g ≤ 2*T := by
  have :=u.head;have :=u.tail;have :=u.maxh;have :=u.maxg
  unfold lossAt;omega

theorem budget (u : Pair T Q a b h g p q) (key : Q<q)
    (e : phi z g-phi a h ≤ 2*(q-1)*h) :
    phi z g-phi a h+lossAt h g ≤ 2*coeff T Q*(q-Q) := by
  have :=u.key;have :=u.base
  have :=Int.mul_le_mul_of_nonneg_right (show 1≤q-Q by omega) (show 0≤Q-1 by omega)
  have z : q-1≤Q*(q-Q) := by grind
  have :=Int.mul_le_mul_of_nonneg_right u.maxh (show 0≤q-1 by omega)
  have :=Int.mul_le_mul_of_nonneg_left z (show 0≤T by omega)
  have :=Int.mul_le_mul_of_nonneg_left (show 1≤q-Q by omega) (show 0≤T by omega)
  have :=(ceilingLoss u).2
  unfold coeff;grind

theorem contactFormula (u : Pair T Q a b h g p q)
    (z0 : a+v-q=z) :
    (g*g-2*z*g)-(h*h-2*a*h)
    = 2*T*p*(q-Q) - 2*v*g - (h-g)*(h-g) - 2*((T+1)*p*q-a*q-b*p) := by
  have e:=u.turn;have d:=u.widths
  rw [←z0,show b=T*Q+q+g-a by omega,show h=q-p+g by omega]
  grind

theorem paid (u : Pair T Q a b h g p q) (hv : 1≤v)
    (z0 : a+v-q=z) (h0 : h≤a) (t0 : (q≤Q ∧ Q+1≤p) ∨ (Q≤q ∧ p≤Q+1)) :
    phi z g-phi a h+lossAt h g ≤ 2*coeff T Q*(q-Q) := by
  have n : p*(q-Q)≤(Q+1)*(q-Q) := by
    rcases t0 with l|l
    · exact Int.mul_le_mul_of_nonpos_right l.2 (by omega)
    exact Int.mul_le_mul_of_nonneg_right l.2 (by omega)
  have :=Int.mul_le_mul_of_nonneg_left n (show 0≤T by have :=u.base;omega)
  have x:=u.touch;have l:=u.tail
  have :=Int.mul_le_mul_of_nonneg_right hv l
  have d : max (h-g) (g-h) ≤ (h-g)*(h-g) := by
    by_cases j : h=g
    · rw [j];simp
    rcases Int.le_total g h with w|w
    · have :=Int.mul_le_mul_of_nonneg_left (show 1≤h-g by omega) (show 0≤h-g by omega)
      grind
    have :=Int.mul_le_mul_of_nonneg_left (show 1≤g-h by omega) (show 0≤g-h by omega)
    grind
  have a0:=contactFormula u z0
  rw [full h0]
  have b0 : phi z g≤g*g-2*z*g :=cap
  unfold coeff lossAt;grind
end E612.Ivy
