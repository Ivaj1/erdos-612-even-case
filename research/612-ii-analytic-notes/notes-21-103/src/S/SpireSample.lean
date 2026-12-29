import SpireArrival
namespace E612.Spire
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem arrival (k : Int) (g : 1≤k) :
    Below (103850*k) (1366976*k-18) (69998*k+5) (737335*k-18) (62310*k+5) (38338*k) 0 (38338*k) ∧
    Window (103850*k) (62310*k+5) (737335*k-18) (2004305*k+14) (62310*k+5+5) (737335*k-18-14) 10 15 1 := by
  have s0:=Below.stop (r:=103850*k) (A:=737335*k-18) (B:=62310*k+5) (h:=0) (by omega) (by omega)
  have s1:=Crest.prepend _ _ _ _ _ _ _ 13 2 0 (10385*k) 12 14 1 s0 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,2803950*k+5-(737335*k-18+13*i)-(62310*k+5-2*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s1
  have s2:=Crest.prepend _ _ _ _ _ _ _ 12 (-1) 1 (3990*k) 14 13 1 s1 (by omega) (by omega) (by omega)
    (by intro i l u
        let x:=872340*k-18+12*i
        let L:=41540*k+5+i
        let y:=2803950*k+5-x-L
        refine ⟨by omega,y,?_,⟨(x+13)/14,?_⟩,⟨(y+12)/13,?_⟩,⟨L-1,?_⟩⟩
        · constructor <;> try unfold sector
          all_goals try simp only [y,x,L]
          all_goals omega
        · unfold y x L;omega
        · unfold HalfCore.Contact y x L;omega
        · unfold y x L;omega)
  simp +arith only at s2
  have s3:=Crest.prepend _ _ _ _ _ _ _ 14 4 0 (2470*k) 11 15 1 s2 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,2803950*k+6-(920220*k-18+14*i)-(45530*k+5-4*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s3
  have s4:=Crest.prepend _ _ _ _ _ _ _ 12 (-1) 1 (34348*k) 14 13 1 s3 (by omega) (by omega) (by omega)
    (by intro i l u
        let x:=954800*k-18+12*i
        let L:=35650*k+5+i
        let y:=2803950*k+5-x-L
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
end E612.Spire
