import BirchLoad
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}

theorem headroom (hr : 2≤r) (h : Local r t X Y Z) (b : 0<err r X Y Z) :
    (4*r-Y.k)*(err r X Y Z+1)≤t*(3*r-1)+1 := by
  obtain ⟨u,p⟩:=shortage h b
  have m : err r X Y Z+1≤Y.u := by
    have g:=h.gY.2.2.2.2.2.1
    rw [Int.sub_mul,Int.one_mul] at g
    unfold room at u;omega
  have e := h.eq
  have f:=Int.mul_le_mul_of_nonneg_left p (show 0≤2*r-Y.k by have :=h.gY.2.2.2.2.1;omega)
  have g:=Int.mul_le_mul_of_nonneg_left m (show 0≤2*r-1 by omega)
  unfold err at *;grind

theorem lowGap (hr : 2≤r) (h : Local r t X Y Z) (l : Y.k≤r)
    (b : 0<err r X Y Z) : err r X Y Z+2≤t := by
  have e:=headroom (by omega) h b
  have f:=Int.mul_le_mul_of_nonneg_right (show 3*r≤4*r-Y.k by omega)
    (show 0≤err r X Y Z+1 by omega)
  by_cases v : t≤err r X Y Z+1
  · have g:=Int.mul_le_mul_of_nonneg_right v (show 0≤3*r-1 by omega);grind
  omega

theorem smallGap (hr : 3≤r) (ht : t≤r+2)
    (h : Local r t X Y Z) (b : 0<err r X Y Z) :
    err r X Y Z≤2*r-1 := by
  have e:=headroom (by omega) h b
  have f:=Int.mul_le_mul_of_nonneg_right
    (show 2*r≤4*r-Y.k by have :=h.gY.2.2.2.2.1;omega) (show 0≤err r X Y Z+1 by omega)
  have g:=Int.mul_le_mul_of_nonneg_right ht (show 0≤3*r-1 by omega)
  by_cases v : 2*r≤err r X Y Z
  · have j:=Int.mul_le_mul_of_nonneg_left v (show 0≤2*r by omega)
    have :=Int.mul_nonneg (show 0≤r-3 by omega) (show 0≤r by omega)
    grind
  omega

theorem lowOne (hr : 2≤r) (ht : t≤r+2) (h : Local r t X Y Z)
    (l : Y.k≤r) (b : 0<err r X Y Z) : err r X Y Z≤2*r-Y.k := by
  have :=lowGap hr h l b;omega
end E612.Birch
