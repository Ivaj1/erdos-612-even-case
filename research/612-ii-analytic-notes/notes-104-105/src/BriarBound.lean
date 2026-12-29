import BriarFrame
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t x y z u v w p q h f g s b c : Int} {i k n j m : Nat}
variable {H L A X : Seq}

theorem witness (a : Fit r d H L A X k) (len : i+n≤k)
    (pos : 0<gain H L i n) (sz : 3*(j+2)+1≤n) :
    ∃ q x : Int, 2*j+9≤q ∧ 2*(r+2*j+8)+j*(4*j+15)≤x ∧
      x+2≤r*(q-(2*j+5)) ∧ x+(r-1)*q+1≤d := by
  obtain ⟨m,e,c⟩:=spine a len pos
  have z:=frame a (i:=i) (n:=j) (b:=2*j+5) (by omega) (by omega)
    (by intro l hl;have :=c l (by omega);omega)
  rw [show 2*(2*(j:Int)+5)+5=4*j+15 by omega] at z
  obtain ⟨q,x,h₁,h₂,h₃,h₄⟩:=z
  exact ⟨q,x,by omega,by omega,h₃,h₄⟩

theorem uniform (a : Fit r d H L A X k) (len : i+n≤k)
    (pos : 0<gain H L i n) (sz : 3*(j+2)+1≤n) :
    (2*j+11)*r+4*(j:Int)*j+17*j+7≤d := by
  obtain ⟨q,x,e,f,_,g⟩:=witness a len pos sz
  have :=Int.mul_nonneg (show 0≤r-1 by have :=a.rank;omega) (show 0≤q-(2*j+9) by omega)
  grind

theorem nine (a : Fit r (9*(3*r-1)) H L A X k) (len : i+n≤k)
    (pos : 0<gain H L i n) : 2*n+1≤57 := by
  by_cases e : 3*(8+2)+1≤n
  · have :=uniform a len pos e
    simp at this;omega
  obtain ⟨m,z⟩:=shape a len pos;omega

theorem twelve (a : Fit 12 (10*(3*12-1)) H L A X k) (len : i+n≤k)
    (pos : 0<gain H L i n) : 2*n+1≤27 := by
  by_cases e : 3*(3+2)+1≤n
  · obtain ⟨q,x,u,v,w,y⟩:=witness a len pos e
    simp at *;omega
  obtain ⟨m,z⟩:=shape a len pos;omega

theorem sixteen (a : Fit 16 (9*(3*16-1)) H L A X k) (len : i+n≤k)
    (pos : 0<gain H L i n) : 2*n+1≤27 := by
  by_cases e : 3*(3+2)+1≤n
  · obtain ⟨q,x,u,v,w,y⟩:=witness a len pos e
    simp at *;omega
  obtain ⟨m,z⟩:=shape a len pos;omega
end E612.Briar
