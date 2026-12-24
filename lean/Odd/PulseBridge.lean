import Odd.PulseBound
import Odd.PulseGlobal
import Odd.PulseFees

namespace E612.Odd.Pulse
open Adaptive Mesh
set_option maxHeartbeats 3000000
variable {ρ : Spec} {P : ℕ → ℕ}

theorem transported (sz : Sized ρ) (anc : Anchor P) (r : Rows ρ P 60) {i j k s p q : ℕ}
    (ht : i+j+k+1+s=2848) (hs : s ≤ 1) (hp : 1 ≤ p) (hp' : p ≤ 36) (hq : 1 ≤ q)
    (hq' : q < 36) (act : permit ρ i j s p q) :
    correction ρ P i (2*(j:ℤ)+s) p - correction ρ P j (2*(k:ℤ)+s) q + ρ.credit q
      ≤ ((q:ℤ)-ρ.t)*(65536+Grid.slope (plane P) j (2*(k:ℤ)+s)) := by
  have h := every sz anc r ht hs
  rw [slope_eq P ht hs,corr_eq h ht hs hp hp',
      corr_eq h.rotate (by omega) hs hq (by omega)]
  exact (G_rule h).2.2.2 p q hp hp' hq hq' act

noncomputable def chart (sz : Sized ρ) (anc : Anchor P) (r : Rows ρ P 60) : Sheet ρ where
  P := plane P
  G := correction ρ P
  P_bounds := plane_limits P
  G_bounds := corr_limits ρ P
  cyclic := cycle P
  slope := Pulse.all_slopes sz anc r
  transfer := by
    intro j l u w hj hj' hl hl' hu hu' hw hw' hf
    let i := 2847-j-l/2-l%2
    have hi : 0 ≤ i := by unfold i; omega
    have act : Pulse.permit ρ i.toNat j.toNat (l%2).toNat u.toNat w := by
      unfold Pulse.permit
      have e₁ : (i.toNat:ℤ)=i := by omega
      have e₂ : (j.toNat:ℤ)=j := by omega
      have e₃ : ((l%2).toNat:ℤ)=l%2 := by omega
      have e₄ : (u.toNat:ℤ)=u := by omega
      zify
      simp only [e₁,e₂,e₃,e₄]
      exact hf
    have q := Pulse.transported sz anc r (i:=i.toNat) (j:=j.toNat) (k:=(l/2).toNat)
      (s:=(l%2).toNat) (p:=u.toNat) (q:=w)
      (by unfold i; omega) (by omega) (by omega) (by omega) hw hw' act
    rw [show (i.toNat:ℤ)=i by omega,show (j.toNat:ℤ)=j by omega,
        show ((l%2).toNat:ℤ)=l%2 by omega,show (u.toNat:ℤ)=u by omega,
        show 2*((l/2).toNat:ℤ)+l%2=l by omega] at q
    exact q

theorem verified (safe : Safe ρ) (anc : Anchor P) (data : Rows ρ P 60)
    {r : ℕ} (hr : ρ.start ≤ r) : Claim r (ρ.t*(3*r-1)) :=
  Pulse.claim (chart safe.2.1 anc data) safe hr

end E612.Odd.Pulse
