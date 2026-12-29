import CovePeak
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem endRun (k : Int) (g : 2≤k) (i : Nat) (d : i≤136*k+2) :
    Below (2500*k) (18000*k+1+13*i) (1575*k+4-i) (18000*k+1) (1575*k+4) i 0 i := by
  induction i with
  | zero =>
    simp only [show ((0:Nat):Int)=0 from rfl,Int.mul_zero,Int.add_zero,Int.sub_zero]
    exact .stop (by omega) (by omega)
  | succ i ih =>
    have u:=ih (by omega)
    have w : Window (2500*k) (1575*k+4-(i.succ:Int)) (18000*k+1+13*(i.succ:Int))
        (47925*k-1-12*(i.succ:Int)) (1575*k+4-i) (18000*k+1+13*i) 13 14 1 := by
      apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega
    refine shiftRoad (Below.move (by omega) (by omega : 0≤(i.succ:Int)) w
      (shiftRoad u (by omega : (i:Int)=(i.succ:Int)-(13+14+1-27)) rfl rfl)) rfl (by omega) (by omega)

theorem topRun (k : Int) (g : 2≤k) (i : Nat) (d : i≤1061*k-3) :
    Below (2500*k) (12*(1439*k+2+i)+2500*k+3) (1439*k+2+i)
      (18000*k+1) (1575*k+4) (136*k+2+i) 0 (136*k+2+i) := by
  induction i with
  | zero =>
    have f:=endRun k g (136*k+2).toNat (by omega)
    rw [show 18000*k+1+13*((136*k+2).toNat:Int)=12*(1439*k+2+((0:Nat):Int))+2500*k+3 by omega,
        show 1575*k+4-((136*k+2).toNat:Int)=1439*k+2+((0:Nat):Int) by omega] at f
    exact shiftRoad f (by omega) (by omega) rfl
  | succ i ih =>
    have b:=ih (by omega)
    have f:=Tide.line (1250*k) (1439*k+2+(i.succ:Int)) (by omega) (by omega) (by omega)
    rw [show 2*(1250*k)=2500*k by omega,
        show 1439*k+2+(i.succ:Int)-1=1439*k+2+i by omega,
        show 12*(1439*k+2+(i.succ:Int))+2500*k-9=12*(1439*k+2+i)+2500*k+3 by omega] at f
    refine shiftRoad (Below.move (by omega) (by omega : 0≤136*k+2+(i.succ:Int)) f
      (shiftRoad b (by omega : 136*k+2+(i:Int)=136*k+2+(i.succ:Int)-(14+13+1-27)) rfl rfl)) rfl
        (by omega) (by omega)

theorem sample (k : Int) (g : 2≤k) :
    Below (2500*k) (32500*k-9) (2500*k-1) (18000*k+1) (1575*k+4) (1197*k-1) 0 (1197*k-1) ∧
    Window (2500*k) (1575*k+4) (18000*k+1) (47925*k-4) (1575*k+9) (18000*k-13) 10 15 1 := by
  have b:=topRun k g (1061*k-3).toNat (by omega)
  rw [show 12*(1439*k+2+((1061*k-3).toNat:Int))+2500*k+3=32500*k-9 by omega,
      show 1439*k+2+((1061*k-3).toNat:Int)=2500*k-1 by omega] at b
  refine ⟨shiftRoad b (by omega) (by omega) rfl,?_⟩
  apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega

theorem better (k : Int) (g : 2≤k) :
    let b:=2*(1197*k-1)-Reef.tag (2500*k) (32500*k-9) (2500*k-1)
    ¬Sound.shielded (2500*k) (18000*k+1) (1575*k+4) b ∧
      funded (2500*k) (18000*k+1) (1575*k+4) b := by
  have e:=Tide.initial (1250*k) (by omega)
  rw [show 2*(1250*k)=2500*k by omega, show 26*(1250*k)=32500*k by omega] at e
  have :=Reef.tagBound (by omega : 16≤2500*k)
    (show sector (2500*k) (32500*k-9) (2500*k-1) by unfold sector;omega)
  dsimp only
  constructor
  · unfold Sound.shielded Sound.region ticket fence Sea.wall ticket3 middle Sea.wide;omega
  apply cover
  unfold target live score firstCap nextCap;omega
end E612.Cove
