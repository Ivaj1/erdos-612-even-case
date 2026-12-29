import BriarPath
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t x y z u v w p q h f g s b c : Int} {i k n j m : Nat}
variable {H L A X : Seq}

def left (H L : Seq) (i : Nat) := H i+H (i+1)-2*L i-L (i+1)
def right (H L : Seq) (i : Nat) := H i+H (i+1)-2*L (i+2)-L (i+1)

theorem reserve (a : Row r d x y z u v w p q h f g s) :
    q+s+1≤h+g := by
  obtain ⟨hr,hp,hg,hx,hy,hz,hu,hv,hw,e₁,e₂,e₃,e₄,k,l⟩:=a
  by_cases j : h+g≤q+s
  · have :=Int.mul_le_mul_of_nonneg_left j (show 0≤r by omega)
    simp only [Int.mul_add] at this;omega
  omega

theorem edge (hr : 2≤r) (lp : 1≤p) (a : r*(f-p)≤h-q-2)
    (pos : 0<q+f-2*p-h) : p+h<q := by
  by_cases e : q≤p+h
  · have :=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤f-p by omega);grind
  omega

theorem ledger (a : Fit r d H L A X k) (len : i+n+2≤k) :
    2*gain H L i (n+2)+n≤left H L i+right H L (i+n) := by
  induction n with
  | zero =>
    simp only [left,right,Nat.add_zero,Int.natCast_zero,gain,show i+1+1=i+2 by omega];omega
  | succ n ih =>
    have z:=ih (by omega)
    have j:=reserve (read a (i:=i+n) (by omega))
    rw [show n+1+2=n+2+1 by omega,back]
    simp only [right,show i+(n+1)=i+n+1 by omega,show i+(n+2)=i+n+2 by omega,
      show i+n+1+1=i+n+2 by omega,show i+n+1+2=i+n+3 by omega,
      Int.natCast_add, Int.natCast_one] at z ⊢
    omega

theorem polar (a : Fit r d H L A X k) (len : i+n+2≤k)
    (pos : 0<gain H L i (n+2)) :
    L i+L (i+1)<H i ∨ L (i+n+1)+L (i+n+2)<H (i+n+1) := by
  have m:=ledger a len
  by_cases b : 0<left H L i
  · have z:=across (a.odd i (by omega)) (a.even i (by omega)) (a.odd (i+1) (by omega))
      (a.neg i (by omega)) (a.pos i (by omega)) (a.pos (i+1) (by omega)) (a.neg (i+2) (by omega))
    exact .inl (edge a.rank (a.lo i (by omega)) z.2 b)
  · have z:=across (a.odd (i+n) (by omega)) (a.even (i+n) (by omega)) (a.odd (i+n+1) (by omega))
      (a.neg (i+n) (by omega)) (a.pos (i+n) (by omega)) (a.pos (i+n+1) (by omega))
      (a.neg (i+n+2) len)
    have c:=edge a.rank (a.lo (i+n+2) len) z.1 (by unfold right at m;omega)
    exact .inr (by omega)
end E612.Briar
