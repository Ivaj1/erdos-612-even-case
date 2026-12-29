import BriarSpace
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t x y z u v w p q h f g s b c : Int} {i k n j m : Nat}
variable {H L A X : Seq}

theorem economy (a : Fit r (t*(3*r-1)) H L A X k) (ht : 1≤t)
    (c : Caps r H L A X k) (len : i+(3*m+1)≤k) (pos : 0<gain H L i (3*m+1))
    (l : r*s+H i-L i<X (i+1))
    (u : H (i+3*m)-L (i+3*m+1)<X (i+3*m)) :
    gain H L i (3*m+1) + s + L (i+1)+L (i+3*m)+4*m≤3*t-1 := by
  induction m generalizing i s with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at len pos u ⊢
    have j:=(ends a len pos).2.1
    have z:=highCost (h:=L (i+1)) (p:=L i) (f:=0) a.rank ht (a.pos i len) (by omega)
      (by rw [Int.mul_zero,Int.zero_add];exact u) l (a.odd i len)
    rw [gain,gain];omega
  | succ m ih =>
    rw [show 3*(m+1)+1=3*m+1+3 by omega] at len pos ⊢
    have v:=(ends a len pos).2.1
    have x:=(shorter a len pos).1
    have y:=alignedLow a ht c (i:=i) (by omega) v
    have l₁:=a.odd i (by omega)
    have l₂:=a.even i (by omega)
    have j₁:=a.pos (i+1) (by omega)
    have q:=highCost (h:=L (i+1)) (p:=L i) (f:=H (i+1)) a.rank ht (a.pos i (by omega)) (by omega) (by omega) l l₁
    have z:=guardFront a.toChain (i:=i) (by omega) (Int.le_of_lt v)
    have h:=ends a (i:=i+3) (n:=3*m+1) (by omega) (by omega)
    have b:=guardRear a.toChain (i:=i+2) (by omega) (by
      unfold peak;rw [show i+2+1=i+3 by omega];exact Int.le_of_lt h.2.1)
    have l₃:=a.even (i+2) (by omega)
    have l₄:=a.odd (i+3) (by omega)
    have j₂:=a.pos (i+2) (by omega)
    rw [show i+2+1=i+3 by omega] at l₃
    have g:=ih (i:=i+3) (s:=H (i+2)) (by omega) (by omega)
      (by omega) (by rw [show i+3+3*m=i+3*(m+1) by omega];exact u)
    rw [gain,gain,gain,show i+1+1=i+2 by omega,show i+2+1=i+3 by omega]
    rw [show i+3+3*m=i+3*(m+1) by omega,show i+3+1=i+4 by omega] at g
    rw [show i+2+2=i+4 by omega] at b
    omega
end E612.Briar
