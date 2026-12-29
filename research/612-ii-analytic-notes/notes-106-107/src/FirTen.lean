import FirPick
import FirCash12
namespace E612.Fir
open Large
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W D A : Int}
variable {s w : Vector}
def live (s : Vector) := 
  1≤s.c1 ∧ 1≤s.c2 ∧ 1≤s.c3 ∧ 1≤s.c4 ∧ 1≤s.c5 ∧ 1≤s.c6 ∧ 1≤s.c7 ∧ 1≤s.c8 ∧ 1≤s.c9 ∧ 1≤s.c10 ∧ 1≤s.c11 ∧ 1≤s.c12
theorem active (h : 130≤r) (z : band r s w) : live s := by
  unfold live
  refine ⟨(by have :=(q1 h z).1;omega),(by have :=(q2 h z).1;omega),(by have :=(q3 h z).1;omega),(by have :=(q4 h z).1;omega),(by have :=(q5 h z).1;omega),(by have :=(q6 h z).1;omega),(by have :=(q7 h z).1;omega),(by have :=(q8 h z).1;omega),(by have :=(q9 h z).1;omega),(by have :=(q10 h z).1;omega),(by have :=(q11 h z).1;omega),(by have :=(q12 h z).1;omega)⟩

theorem row1 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+22*s.c1+19*s.c2+23*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5)
      (5+6*s.c1+19*s.c2+23*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1) (s.c1*(11+17+1-3*10)) := by
  unfold live at l
  apply series (p:=11) (q:=17) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q1 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem row2 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+6*s.c1+19*s.c2+23*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1)
      (5+6*s.c1+4*s.c2+23*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2) (s.c2*(12+16+1-3*10)) := by
  unfold live at l
  apply series (p:=12) (q:=16) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q2 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem row3 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+6*s.c1+4*s.c2+23*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2)
      (5+6*s.c1+4*s.c2+7*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3) (s.c3*(10+17+1-3*10)) := by
  unfold live at l
  apply series (p:=10) (q:=17) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q3 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem row4 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+6*s.c1+4*s.c2+7*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3)
      (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4) (s.c4*(11+16+2-3*10)) := by
  unfold live at l
  apply series (p:=11) (q:=16) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q4 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem row5 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4)
      (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5) (s.c5*(9+17+2-3*10)) := by
  unfold live at l
  apply series (p:=9) (q:=17) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q5 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem row6 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5)
      (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6) (s.c6*(8+17+3-3*10)) := by
  unfold live at l
  apply series (p:=8) (q:=17) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q6 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem row7 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6)
      (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7) (s.c7*(7+17+3-3*10)) := by
  unfold live at l
  apply series (p:=7) (q:=17) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q7 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem row8 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7)
      (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8) (s.c8*(6+18+3-3*10)) := by
  unfold live at l
  apply series (p:=6) (q:=18) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q8 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem row9 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8)
      (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9) (s.c9*(5+19+3-3*10)) := by
  unfold live at l
  apply series (p:=5) (q:=19) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q9 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem row10 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+24*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9)
      (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+11*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+11*s.c10) (s.c10*(6+17+4-3*10)) := by
  unfold live at l
  apply series (p:=6) (q:=17) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q10 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem row11 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+11*s.c10+27*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+11*s.c10)
      (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+11*s.c10+13*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+11*s.c10+13*s.c11) (s.c11*(5+18+4-3*10)) := by
  unfold live at l
  apply series (p:=5) (q:=18) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q11 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem row12 (h : 130≤r) (z : band r s w) (l : live s) :
    Walk r 10 (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+11*s.c10+13*s.c11+24*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+11*s.c10+13*s.c11)
      (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+11*s.c10+13*s.c11+12*s.c12) (5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+11*s.c10+13*s.c11+12*s.c12) (s.c12*(5+17+5-3*10)) := by
  unfold live at l
  apply series (p:=5) (q:=17) (w:=5) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  have a:=q12 h z
  unfold tests; dsimp only; unfold fits
  omega

theorem ten (h : 130≤r) : Counter r 10 := by
  obtain ⟨s,⟨w,z⟩,v,f⟩:=pick r
  have l:=active h z
  have a:=closingCost h z
  have o : Seat.Setup r 10 15 5 (10*(3*r-1)+1-5) := by constructor <;> omega
  have m : ∃ k : Int, 0≤k ∧ 2*(distance s+5)+14*k=10*(3*r-1)+1-5 ∧
      10*(3*r-1)+1-5-(distance s+5)≤(2*r-5)*15 ∧ 1-10+(2*15+1-3*10)*k-2*win s<0 := by
    refine ⟨3*v-3*r-12+2*win s,?_⟩
    unfold win distance at *;omega
  obtain ⟨k,k1,k2,k3,k4⟩:=m
  have g:=(((((((((((row1 h z l).join (row2 h z l)).join (row3 h z l)).join (row4 h z l)).join (row5 h z l)).join (row6 h z l)).join (row7 h z l)).join (row8 h z l)).join (row9 h z l)).join (row10 h z l)).join (row11 h z l)).join (row12 h z l)
  apply Lane.close (x:=5+6*s.c1+4*s.c2+7*s.c3+5*s.c4+8*s.c5+9*s.c6+10*s.c7+12*s.c8+14*s.c9+11*s.c10+13*s.c11+12*s.c12) (D:=distance s) o k1 k2 k3 k4
  rw [show distance s+5=5+22*s.c1+19*s.c2+23*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12 by unfold distance;omega,
      show -win s=(s.c1*(11+17+1-3*10))+(s.c2*(12+16+1-3*10))+(s.c3*(10+17+1-3*10))+(s.c4*(11+16+2-3*10))+(s.c5*(9+17+2-3*10))+(s.c6*(8+17+3-3*10))+(s.c7*(7+17+3-3*10))+(s.c8*(6+18+3-3*10))+(s.c9*(5+19+3-3*10))+(s.c10*(6+17+4-3*10))+(s.c11*(5+18+4-3*10))+(s.c12*(5+17+5-3*10)) by unfold win;omega]
  exact g
end E612.Fir
