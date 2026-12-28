import Telescope
import FourGeo
namespace E612.Spine
open Balance Seams Ledger
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {N M x z u v r L y R p q w i j A B a b : Int}


def lift (N x : Int) := max 0 (x-8*N)
def f (N M x i : Int) := M*(4*lift N x-x)-475*N^2*i

theorem backward (hn : 15≤N) (hm : 0<M) (hx : 1≤x) (ha : 1≤x-a) (e : 0≤a)
    (gx : den N x*i=M) (gr : den N (x-a)*j=M) :
    -(M*a)≤2*(f N M x i-f N M (x-a) j) ∧
    f N M x i-f N M (x-a) j≤8*(M*a) ∧
    (8*N≤x-a → 3*(M*a)≤f N M x i-f N M (x-a) j) ∧
    (9*N≤x → a≤24 → 3*(M*a)≤2*(f N M x i-f N M (x-a) j)) := by
  let T := -M*a-475*N^2*(i-j)
  let P := den N x * den N (x-a)
  have h0 := mul (show 0≤M by omega) e
  have lo : 225*N^2≤P := by
    have k := mul (show 0≤den N x-15*N by unfold den; omega)
      (show 0≤den N (x-a) by unfold den; omega)
    have t := mul (show 0≤den N (x-a)-15*N by unfold den; omega) (show 0≤15*N by omega)
    unfold P; grind
  have pd : 0<P := by
    have := Int.mul_pos (show 0<N by omega) (show 0<N by omega)
    grind
  have id : (T+M*a)*P=1900*N^2*(M*a) := by
    have e : (j-i)*P=4*M*a := by
      calc
        _ = den N x*(den N (x-a)*j)-den N (x-a)*(den N x*i) := by unfold P; grind
        _ = _ := by rw [gx,gr]; unfold den; grind
    have := congrArg (fun b:Int => 475*N^2*b) e
    unfold T; grind
  have tm : -M*a≤T := by
    apply Int.le_of_mul_le_mul_right _ pd
    have := mul (Balance.sq N) h0
    grind
  have low : 0≤lift N x-lift N (x-a) := by unfold lift; omega
  have hi : lift N x-lift N (x-a)≤a := by unfold lift; omega
  have eq : f N M x i-f N M (x-a) j=T+4*M*(lift N x-lift N (x-a)) := by
    unfold T f; grind
  have sl := mul (show 0≤M by omega) low
  have su := mul (show 0≤M by omega) (show 0≤a-(lift N x-lift N (x-a)) by omega)
  refine ⟨?_,?_,?_,?_⟩
  · by_cases c : x≤10*N
    · have ph : P≤3136*N^2 := by
        have := mul (show 0≤56*N-den N x by unfold den; omega)
          (show 0≤den N (x-a) by unfold den; omega)
        have := mul (show 0≤56*N-den N (x-a) by unfold den; omega) (show 0≤56*N by omega)
        unfold P; grind
      have ht : -(M*a)≤2*T := by
        apply Int.le_of_mul_le_mul_right _ pd
        have := mul (show 0≤3800*N^2-P by have := Balance.sq N; omega) h0
        grind
      grind
    have := mul (show 0≤M by omega) (show 0≤8*(lift N x-lift N (x-a))-a by unfold lift; omega)
    grind
  · by_cases c : x≤8*N
    · have ht : T≤8*(M*a) := by
        apply Int.le_of_mul_le_mul_right _ pd
        have := mul (show 0≤9*P-1900*N^2 by have := Balance.sq N; omega) h0
        grind
      rw [show lift N x=0 by unfold lift; omega,show lift N (x-a)=0 by unfold lift; omega] at eq
      grind
    have ph : 705*N^2≤P := by
      have := mul (show 0≤den N x-47*N by unfold den; omega)
        (show 0≤den N (x-a) by unfold den; omega)
      have := mul (show 0≤den N (x-a)-15*N by unfold den; omega) (show 0≤47*N by omega)
      unfold P; grind
    have ht : T≤4*(M*a) := by
      apply Int.le_of_mul_le_mul_right _ pd
      have := mul (show 0≤5*P-1900*N^2 by have := Balance.sq N; omega) h0
      grind
    grind
  · intro e
    have k : lift N x-lift N (x-a)=a := by unfold lift; omega
    rw [k] at eq
    grind
  · intro e h
    have := mul (show 0≤M by omega) (show 0≤8*(lift N x-lift N (x-a))-5*a by unfold lift; omega)
    grind

theorem anyJump (hn : 15≤N) (hm : 0<M) (hx : 1≤x) (ha : 1≤x-a)
    (gx : den N x*i=M) (gr : den N (x-a)*j=M) :
    0≤2*(f N M x i-f N M (x-a) j)+M*loss a := by
  by_cases e : 0≤a
  · have := (backward hn hm hx ha e gx gr).1
    rw [show loss a=a by unfold loss; omega]
    omega
  have := (backward (a:= -a) hn hm ha (by omega) (by omega) gr
    (show den N (x-a- -a)*i=M by rw [show x-a- -a=x by omega];exact gx)).2.1
  rw [show x-a- -a=x by omega] at this
  rw [show loss a= -16*a by unfold loss; omega]
  grind
end E612.Spine
