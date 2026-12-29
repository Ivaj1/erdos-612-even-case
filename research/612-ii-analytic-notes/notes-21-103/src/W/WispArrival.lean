import WispFund
namespace E612.Wisp
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem arrival (k : Int) (g : 100≤k) :
    Below (4000*k) (52649*k-12) (2702*k-1) (28694*k) (2358*k) (1478*k-1) 0 (1478*k-1) ∧
    Window (4000*k) (2358*k) (28694*k) (76948*k+1) (2358*k+5) (28694*k-14) 10 15 1 := by
  have s0:=Below.stop (r:=4000*k) (A:=28694*k) (B:=2358*k) (h:=0) (by omega) (by omega)
  have s1:=Crest.prepend _ _ _ _ _ _ _ 13 2 0 (375*k) 12 14 1 s0 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,108000*k+5-(28694*k+13*i)-(2358*k-2*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s1
  have s2:=Crest.prepend _ _ _ _ _ _ _ 12 (-1) 1 (155*k) 14 13 1 s1 (by omega) (by omega) (by omega)
    (by intro i l u
        let x:=33569*k+12*i
        let L:=1608*k+i
        let y:=108000*k+5-x-L
        refine ⟨by omega,y,?_,⟨(x+13)/14,?_⟩,⟨(y+12)/13,?_⟩,⟨L-1,?_⟩⟩
        · constructor <;> try unfold sector
          all_goals try simp only [y,x,L]
          all_goals omega
        · unfold y x L;omega
        · unfold HalfCore.Contact y x L;omega
        · unfold y x L;omega)
  simp +arith only at s2
  have s3:=Crest.prepend _ _ _ _ _ _ _ 14 4 0 (96*k) 11 15 1 s2 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,108000*k+6-(35429*k+14*i)-(1763*k-4*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s3
  have s4:=Crest.prepend _ _ _ _ _ _ _ 12 (-1) 1 (1323*k-1) 14 13 1 s3 (by omega) (by omega) (by omega)
    (by intro i l u
        let x:=36773*k+12*i
        let L:=1379*k+i
        let y:=108000*k+5-x-L
        refine ⟨by omega,y,?_,⟨(x+13)/14,?_⟩,⟨(y+12)/13,?_⟩,⟨L-1,?_⟩⟩
        · constructor <;> try unfold sector
          all_goals try simp only [y,x,L]
          all_goals omega
        · unfold y x L;omega
        · unfold HalfCore.Contact y x L;omega
        · unfold y x L;omega)
  simp +arith only at s4
  refine ⟨by simpa +arith using s4,?_⟩
  apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega
end E612.Wisp
