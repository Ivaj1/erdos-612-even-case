import JettyFit
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

variable {c : Int}
theorem direct (hr : 16≤r) (hx : x≤(2*r-1)*p-1)
    (hc : c≤7) (e : p+8≤2*c) : x≤(2*c-2)*r-7 := by
  have :=Int.mul_le_mul_of_nonneg_left (show p≤2*c-8 by omega) (show 0≤2*r-1 by omega)
  have :=Int.mul_nonneg (show 0≤7-c by omega) (show 0≤r-1 by omega)
  grind

theorem indirect (hr : 16≤r) (hx : x≤(2*r-1)*p-1)
    (hc : c≤7) (hp : 1≤p) (e : p+9≤2*c) (v : 4*A≤2*x+27*r-10) :
    A≤(2*c-2)*r-7 := by
  have :=Int.mul_le_mul_of_nonneg_left (show p≤2*c-9 by omega) (show 0≤2*r-1 by omega)
  grind

theorem side (hr : 16≤r) (hq : 63≤q) (ha : 1≤A) (hz : 1≤z)
    (ca : 2*A≤27*r-10) (hp : 1≤p) (hx : x≤(2*r-1)*p-1)
    (e : p+8≤2*c) (b : A≤x ∨ p+9≤2*c ∧ 4*A≤2*x+27*r-10) :
    fit r q A z c := by
  apply loadAt hr hq ha hz ca (by omega)
  intro h
  rcases b with g|⟨f,u⟩
  · exact Int.le_trans g (direct hr hx h e)
  exact indirect hr hx h hp f u
end E612.Jetty
