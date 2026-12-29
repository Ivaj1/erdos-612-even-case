import QuayFinal
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem firstPart (k L : Int) (g : 2≤k) (a : 84*k+1≤L) (b : L≤160*k) :
    Window (200*k) L (12*L+640*k) (4760*k+5-13*L) (L-1) (12*L+640*k-12) 14 13 1 := by
  refine ⟨?_,⟨(12*L+640*k+13)/14,?_⟩,⟨(4760*k+17)/13-L,?_⟩,⟨L-1,?_⟩⟩
  · constructor <;> try unfold sector
    all_goals omega
  · omega
  · unfold HalfCore.Contact;omega
  · omega

theorem neutralRun (k : Int) (g : 2≤k) (i : Nat) (d : i≤19*k) :
    Below (200*k) (1401*k+13*i) (122*k-2*i) (1401*k) (122*k) 0 0 0 := by
  induction i with
  | zero =>
    simp only [show ((0:Nat):Int)=0 from rfl,Int.mul_zero,Int.add_zero,Int.sub_zero]
    exact .stop (by omega) (by omega)
  | succ i ih =>
    have u:=ih (by omega)
    have w : Window (200*k) (122*k-2*(i.succ:Int)) (1401*k+13*(i.succ:Int))
        (3877*k+3-11*(i.succ:Int)) (122*k-2*i) (1401*k+13*i) 12 14 1 := by
      apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega
    exact Below.move (by omega) (by omega : (0:Int)≤0) w u

theorem run (k : Int) (g : 2≤k) (i : Nat) (d : i≤76*k) :
    Below (200*k) (12*(84*k+i)+640*k) (84*k+i)
      (1401*k) (122*k) i 0 i := by
  induction i with
  | zero =>
    have f:=neutralRun k g (19*k).toNat (by omega)
    rw [show 1401*k+13*((19*k).toNat:Int)=12*(84*k+((0:Nat):Int))+640*k by omega,
        show 122*k-2*((19*k).toNat:Int)=84*k+((0:Nat):Int) by omega] at f
    exact f
  | succ i ih =>
    have u:=ih (by omega)
    have f:=firstPart k (84*k+(i.succ:Int)) g (by omega) (by omega)
    rw [show 84*k+(i.succ:Int)-1=84*k+i by omega,
        show 12*(84*k+(i.succ:Int))+640*k-12=12*(84*k+i)+640*k by omega] at f
    refine shiftRoad (Below.move (by omega) (by omega : 0≤(i.succ:Int)) f
      (shiftRoad u (by omega : (i:Int)=(i.succ:Int)-(14+13+1-27)) rfl rfl)) rfl (by omega) (by omega)

theorem sample (k : Int) (g : 2≤k) :
    Below (200*k) (2560*k) (160*k) (1401*k) (122*k) (76*k) 0 (76*k) ∧
    Window (200*k) (122*k) (1401*k) (3877*k+1) (122*k+5) (1401*k-14) 10 15 1 := by
  have b:=run k g (76*k).toNat (by omega)
  rw [show 12*(84*k+((76*k).toNat:Int))+640*k=2560*k by omega,
      show 84*k+((76*k).toNat:Int)=160*k by omega] at b
  refine ⟨shiftRoad b (by omega) (by omega) rfl,?_⟩
  apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega
end E612.Quay
