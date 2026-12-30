import IvyTouch
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

structure Pair (T Q a b h g p q : Int) : Prop where
  base : 1≤T
  key : 1≤Q
  ax : 1≤a
  by' : 1≤b
  ph : 1≤p
  qg : 1≤q
  head : 0≤h
  tail : 0≤g
  maxh : h≤T
  maxg : g≤T
  turn : h-g=q-p
  widths : a+b=T*Q+q+g
  touch : a*q+b*p≤(T+1)*p*q

theorem atQ (u : Pair T Q a b h g p q) :
    a*(q-p) ≤ p*(T*(q-Q)-g) ∧ b*(p-q)≤q*(T*(p-Q)-h) := by
  have v:=u.touch;have w:=u.widths;have :=u.turn
  have : a+b=T*Q+p+h := by omega
  constructor
  · have : (a+b)*p=(T*Q+q+g)*p:=congrArg (·*p) w
    grind
  have : (a+b)*q=(T*Q+p+h)*q:=congrArg (·*q) this
  grind

theorem threshold (u : Pair T Q a b h g p q) (l : q≤Q) :
    (p>Q ∨ (p=Q ∧ q=Q ∧ g=0)) ∧ h≤a := by
  have x:=u.ax;have y:=u.by';have j:=u.ph;have k:=u.qg
  have d:=u.turn;have s:=u.head;have v:=u.tail;have t:=u.base
  obtain ⟨e,f⟩:=atQ u
  have le : T*(q-Q)≤0:=Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have z : p≥q := by
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤p by omega)
      (show T*(q-Q)-g≤0 by omega)
    by_cases a' : 1≤q-p
    · have :=Int.mul_le_mul_of_nonneg_left a' (show 0≤a by omega)
      grind
    omega
  constructor
  · by_cases l' : p≤Q
    · have :=Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤T by omega) (show p-Q≤0 by omega)
      have :=Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤q by omega)
        (show T*(p-Q)-h≤0 by omega)
      have :=Int.mul_le_mul_of_nonneg_right y (show 0≤p-q by omega)
      have :=Int.mul_le_mul_of_nonneg_right j (show 0≤g-T*(q-Q) by omega)
      have :=Int.mul_le_mul_of_nonneg_right t (show 0≤Q-q by omega)
      have equal : p=q := by grind
      rw [equal] at e;right;grind
    omega
  by_cases r0 : a<h
  · have :=Int.mul_le_mul_of_nonneg_left (show a≤g by omega) (show 0≤p by omega)
    have :=Int.mul_le_mul_of_nonneg_left le (show 0≤p by omega)
    have :=Int.mul_le_mul_of_nonneg_left k (show 0≤a by omega)
    grind
  omega
end E612.Ivy
