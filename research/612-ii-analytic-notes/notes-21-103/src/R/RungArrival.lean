import CrestCase
import RungBudget
namespace E612.Rung
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem arrival (k : Int) (g : 100≤k) :
    Below (1000*k) (13133*k-12) (734*k-1) (6309*k) (1300*k) (314*k-1) 0 (314*k-1) ∧
    Window (1000*k) (1300*k) (6309*k) (19391*k) (1300*k+6) (6309*k-13) 9 15 2 := by
  have s0:=Below.stop (r:=1000*k) (A:=6309*k) (B:=1300*k) (h:=0) (by omega) (by omega)
  have s1:=Crest.prepend _ _ _ _ _ _ _ 13 5 0 (96*k) 10 15 2 s0 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,27000*k+6-(6309*k+13*i)-(1300*k-5*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s1
  have s2:=Crest.prepend _ _ _ _ _ _ _ 15 6 0 (12*k) 10 16 1 s1 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,27000*k+7-(7557*k+15*i)-(820*k-6*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s2
  have s3:=Crest.prepend _ _ _ _ _ _ _ 14 4 0 (19*k) 11 15 1 s2 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,27000*k+6-(7737*k+14*i)-(748*k-4*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s3
  have s4:=Crest.prepend _ _ _ _ _ _ _ 13 2 0 (80*k) 12 14 1 s3 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,27000*k+5-(8003*k+13*i)-(672*k-2*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s4
  have s5:=Crest.prepend _ _ _ _ _ _ _ 14 4 0 (23*k) 11 15 1 s4 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,27000*k+6-(9043*k+14*i)-(512*k-4*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s5
  have s6:=Crest.prepend _ _ _ _ _ _ _ 12 (-1) 1 (314*k-1) 14 13 1 s5 (by omega) (by omega) (by omega)
    (by intro i l u
        let x:=9365*k+12*i
        let L:=420*k+i
        let y:=27000*k+5-x-L
        refine ⟨by omega,y,?_,⟨(x+13)/14,?_⟩,⟨(y+12)/13,?_⟩,⟨L-1,?_⟩⟩
        · constructor <;> try unfold sector
          all_goals try simp only [y,x,L]
          all_goals omega
        · unfold y x L;omega
        · unfold HalfCore.Contact y x L;omega
        · unfold y x L;omega)
  simp +arith only at s6
  refine ⟨by simpa +arith using s6,?_⟩
  apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega
end E612.Rung
