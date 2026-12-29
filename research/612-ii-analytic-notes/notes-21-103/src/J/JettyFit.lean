import ShoalFinal
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

theorem loadAt (hr : 16≤r) (hq : 63≤q) (hx : 1≤x) (hz : 1≤z)
    (cap : 2*x≤27*r-10) (hp : 4≤p)
    (small : p≤7 → x≤(2*p-2)*r-7) : fit r q x z p := by
  let c := min 8 p
  have v : 4≤c := by unfold c;omega
  have t : c≤8 := by unfold c;omega
  have f : x≤(2*c-2)*r-7 := by
    by_cases a : 8≤p
    · rw [show c=8 by unfold c;omega];omega
    rw [show c=p by unfold c;omega]
    exact small (by omega)
  have g : (63-c)*(x+c-1)≤c*(99*r-53) := by
    have h : c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 := by omega
    rcases h with h|h|h|h|h <;> rw [h] at f ⊢ <;> omega
  have h : x+c-1≤c*(2*r-1) := by grind
  have k : (q-c)*(x+c-1)≤c*(H r q+z) := by
    have := Int.mul_le_mul_of_nonneg_left h (show 0≤q-63 by omega)
    have := Int.mul_nonneg (show 0≤c by omega) (show 0≤z-1 by omega)
    unfold H;grind
  have b:=bounds hx (show 1≤c by omega)
  have hc : fit r q x z c := by
    refine ⟨by omega,?_⟩
    have := Int.mul_le_mul_of_nonneg_left (show cl x c*c≤x+c-1 by grind) (show 0≤q-c by omega)
    by_cases g : H r q+z<(q-c)*cl x c
    · have := Int.mul_lt_mul_of_pos_left g (show 0<c by omega)
      grind
    omega
  have :=show c≤p by unfold c;omega
  exact better (enough hr (by omega : 14≤q)) hx hx (by omega) hz hz (by omega) (by omega) hc

theorem smaller (s : Window r L x y z R p q w) :
    x≤(2*r-1)*p-1 ∧ z≤(2*r-1)*w-1 := by
  have :=s.start;have :=s.finish
  unfold sector at *
  have v : q<y := by
    have :=s.hL;have :=s.hR;have :=s.triple;have :=s.hr;omega
  have :=Int.mul_lt_mul_of_pos_left v s.hp
  have :=Int.mul_lt_mul_of_pos_left v s.hw
  have :=s.first;have :=s.last
  constructor
  · by_cases u : (2*r-1)*p≤x
    · have :=Int.mul_le_mul_of_nonneg_left u (show 0≤q by have :=s.hq;omega)
      grind
    omega
  by_cases u : (2*r-1)*w≤z
  · have :=Int.mul_le_mul_of_nonneg_left u (show 0≤q by have :=s.hq;omega)
    grind
  omega
end E612.Jetty
