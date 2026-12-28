import Elastic
namespace E612.Spine
open Balance Seams Ledger
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {N M x z u v r L y R p q w i j A B a b : Int}


def band (r A B : Int) := A≤8*(r-1)-6 ∧ B≤8*(r-1)-6 ∧ A+B≤10*(r-1)-10

theorem ceiling (hn : 15≤N) (hm : 0<M) (ha : 1≤A)
    (h : A≤8*N) (gx : den N A*i=M) :
    f N M A i≤M*(2-18*N) := by
  have hd : 0<den N A := by unfold den;omega
  have := mul (show 0≤M by omega) (Balance.sq (2*den N A-87*N))
  have := mul (show 0≤M by omega) (Balance.sq N)
  have := congrArg (fun s:Int => 475*N^2*s) gx
  apply Int.le_of_mul_le_mul_right _ hd
  unfold f
  rw [show lift N A=0 by unfold lift;omega]
  unfold den at *
  grind (ringSteps := 300000)

theorem floor (hn : 15≤N) (hm : 0<M) (hb : N≤B)
    (h : B≤8*N) (gx : den N B*i=M) :
    M*(-26*N)≤f N M B i := by
  have hd : 0<den N B := by unfold den;omega
  have := mul (show 0≤M by omega) (mul (show 0≤B-N by omega) (show 0≤85*N-4*B by omega))
  have := mul (show 0≤M by omega) (show 0≤26*N-B by omega)
  have := congrArg (fun s:Int => 475*N^2*s) gx
  apply Int.le_of_mul_le_mul_right _ hd
  unfold f
  rw [show lift N B=0 by unfold lift;omega]
  unfold den at *
  grind (ringSteps := 300000)

theorem shelf (hn : 15≤N) (hm : 0<M) (hb : 1≤B)
    (h : B≤N) (gx : den N B*i=M) :
    M*((3*(B-1)-1)*(15*N+12)-475*N^2)≤f N M B i*(15*N+12) := by
  have hd : 0<den N B := by unfold den;omega
  have prod : 0≤1900*N^2-4*(15*N+12)*den N B := by
    have := mul (show 0≤16*N-(15*N+12) by omega) (show 0≤den N B by omega)
    have := mul (show 0≤20*N-den N B by unfold den;omega) (show 0≤16*N by omega)
    have := Balance.sq N
    grind
  have := mul (show 0≤M by omega) (mul (show 0≤B-1 by omega) prod)
  have := congrArg (fun s:Int => 475*N^2*(15*N+12)*s) gx
  apply Int.le_of_mul_le_mul_right _ hd
  unfold f
  rw [show lift N B=0 by unfold lift;omega]
  unfold den at *
  grind (ringSteps := 300000)

theorem firstCorner (hn : 15≤N) :
  0≤(15*N+12)*(4*(N+1)*(11*N-1)-16*(8*N-7))-
    (3*N+2)*((3-18*N)*(15*N+12)+475*N^2) := by
  have := Balance.sq (N-15)
  have := mul (Balance.sq (N-15)) (show 0≤N-15 by omega)
  grind

def val (r M A B i j : Int) :=
  16*M*(A-B)+(3*r-1)*(f (r-1) M A i-f (r-1) M B j)

theorem budget (hn : 15≤N) (hm : 0<M) (ha : 1≤A) (hb : 1≤B)
    (bg : band (N+1) A B) (gx : den N A*i=M) (gy : den N B*j=M) :
    val (N+1) M A B i j ≤ 4*M*((N+1)*(room2 (N+1) A B-30)) := by
  have g := ceiling hn hm ha (by unfold band at bg;omega) gx
  unfold val
  rw [show N+1-1=N by omega]
  unfold band at bg
  by_cases l : N≤B
  · have t := floor hn hm l (by omega) gy
    have eq : 8*N≤room2 (N+1) A B-30 := by unfold room2;omega
    have G := mul (show 0≤3*N+2 by omega) (show 0≤M*(2-18*N)-f N M A i+(f N M B j-M*(-26*N)) by omega)
    have := mul (show 0≤M by omega) (mul (show 0≤N+1 by omega)
      (show 0≤room2 (N+1) A B-30-8*N by omega))
    have := mul (show 0≤M by omega) (show 0≤7*N-A+B by omega)
    have := mul (show 0≤M by omega) (show 0≤8*N^2-102*N-4 by have := Balance.sq (N-15);grind)
    grind (ringSteps := 300000)
  have t := shelf hn hm hb (by omega) gy
  have eq : 11*N-1-2*(B-1)≤room2 (N+1) A B-30 := by unfold room2;omega
  have hd : 0<15*N+12 := by omega
  have G := mul (show 0≤3*N+2 by omega)
    (mul (show 0≤15*N+12 by omega) (show 0≤M*(2-18*N)-f N M A i by omega))
  have H := mul (show 0≤3*N+2 by omega)
    (show 0≤f N M B j*(15*N+12)-M*((3*(B-1)-1)*(15*N+12)-475*N^2) by omega)
  have := mul (show 0≤M by omega) (firstCorner hn)
  have := mul (show 0≤M by omega) (mul (show 0≤15*N+12 by omega)
    (mul (show 0≤N+1 by omega) (show 0≤room2 (N+1) A B-30-(11*N-1-2*(B-1)) by omega)))
  have := mul (show 0≤M by omega) (mul (show 0≤15*N+12 by omega)
    (show 0≤8*N-7-A+B by omega))
  have := mul (show 0≤M by omega) (mul (show 0≤15*N+12 by omega)
    (mul (show 0≤B-1 by omega) (show 0≤N-2 by omega)))
  apply Int.le_of_mul_le_mul_right _ hd
  grind (ringSteps := 600000)
end E612.Spine
