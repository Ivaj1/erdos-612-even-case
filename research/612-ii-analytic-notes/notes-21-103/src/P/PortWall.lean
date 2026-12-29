import PortPrice
import SeaRoute
namespace E612.Port
open Sea Hill Bank Bridge Lake Beam Reef
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem enough (hr : 80≤r) (g : 0≤A) (i : 0≤B)
    (t : 2*r≤b) : funded r A B b := by
  intro C D k N o y z R p q w s u v
  have f:=Tide.cap (by omega : 16≤r) g i s
  rw [Tide.units,ite_eq_left (show 50≤r by omega)] at f
  have a : D≤C := (Bank.ends (Lake.forget (Lake.descent s).1)).2.1
  unfold Sea.bill;split
  · have :=(lowTotal u.toStep (by omega)).1
    have :=u.left;have :=u.right;have :=u.hp;have :=u.hw
    obtain ⟨_,d,_⟩:=sliceData (by omega : 0≤C-D) (by omega : 0≤z-R) (by omega)
    have :=Rat.mul_le_mul_of_nonneg_left d
      (show 0≤ -((p+q+w-27:Int):Rat) by have :=Rat.intCast_le_intCast.mpr (by omega : p+q+w-27≤0);grind)
    have :=Rat.intCast_le_intCast.mpr (by omega : -2*(p+q+w-27)≤b-2*k)
    grind
  have :=Rat.intCast_le_intCast.mpr (by omega : -(p+q+w-27)≤b-2*k)
  grind

theorem walls (hr : 80≤r) (f : 1≤B) (t : Below r A B X Y h N h)
    (e : 1≤Y) (u : ¬funded r X Y (2*h-tag r A B)) :
    let b:=2*h-tag r A B
    b<2*r ∧ (14*r-58+2*h-b≤A+B ∨ 27*r-64+2*h-b≤2*A+B) := by
  have d : B≤A:=(Bank.ends (Lake.forget t)).1
  have d1 : Y≤X:=(Bank.ends (Lake.forget t)).2.1
  have :=(Lake.roof t).1
  have y:=distance (by omega) d f (Int.le_refl (tag r A B))
  have g : 2*h-tag r A B<2*r := by
    by_cases w : 2*r≤2*h-tag r A B
    · exact False.elim (u (enough hr (by omega) (by omega) w))
    omega
  dsimp only;omega
end E612.Port
