import CrestTop
import PortActual
namespace E612.Crest
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem prepend (r X Y C D h N a c m n p q w : Int)
    (s : Below r X Y C D h N h) (g : 0≤n) (d : 0≤m)
    (t : p+q+w-27=m)
    (f : ∀ i : Int, 1≤i → i≤n →
      Y-c*i≤X+a*i ∧ ∃ y, Window r (Y-c*i) (X+a*i) y (Y-c*(i-1)) (X+a*(i-1)) p q w) :
    Below r (X+a*n) (Y-c*n) C D (h+m*n) N (h+m*n) := by
  have hn := (roof s).1
  have aux (l : Nat) (u : (l:Int)≤n) :
      Below r (X+a*l) (Y-c*l) C D (h+m*l) N (h+m*l) := by
    induction l with
    | zero => simpa using s
    | succ l ih =>
      obtain ⟨e,_,v⟩:=f (l.succ:Int) (by omega) u
      rw [show (l.succ:Int)-1=(l:Int) by omega] at v
      have j : h+m*(l.succ:Int)=h+m*l+m := by grind
      have pos:=Int.mul_nonneg d (show 0≤(l:Int) by omega)
      refine shiftRoad (Below.move e (by omega : 0≤h+m*(l.succ:Int)) v
        (shiftRoad (ih (by omega)) (by omega : h+m*l=h+m*(l.succ:Int)-(p+q+w-27)) rfl rfl)) rfl (by grind) (by omega)
  simpa only [Int.toNat_of_nonneg g] using aux n.toNat (by omega)

theorem arrival (k : Int) (g : 4≤k) :
    Below (1000*k) (13094*k-12) (812*k-1) (6700*k) (1475*k) (347*k-1) 0 (347*k-1) ∧
    Window (1000*k) (1475*k) (6700*k) (18825*k) (1475*k+6) (6700*k-13) 9 15 2 := by
  have s0:=Below.stop (r:=1000*k) (A:=6700*k) (B:=1475*k) (h:=0) (by omega) (by omega)
  have s1:=prepend _ _ _ _ _ _ _ 13 5 0 (90*k) 10 15 2 s0 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,27000*k+6-(6700*k+13*i)-(1475*k-5*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s1
  have s2:=prepend _ _ _ _ _ _ _ 14 6 1 (40*k) 10 16 2 s1 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,27000*k+7-(7870*k+14*i)-(1025*k-6*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s2
  have s3:=prepend _ _ _ _ _ _ _ 14 4 0 (70*k) 11 15 1 s2 (by omega) (by omega) (by omega)
    (by intro i l u
        exact ⟨by omega,27000*k+6-(8430*k+14*i)-(785*k-4*(i-1)),by
          apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega⟩)
  simp +arith only at s3
  have s4:=prepend _ _ _ _ _ _ _ 12 (-1) 1 (307*k-1) 14 13 1 s3 (by omega) (by omega) (by omega)
    (by intro i l u
        let x:=9410*k+12*i
        let L:=505*k+i
        let y:=27000*k+5-x-L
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
end E612.Crest
