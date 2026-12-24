import Odd.WideBound
import Odd.AdaptiveFees
import Odd.AdaptiveGlobal

/-! A checked adaptive chart implies the EPPT bound for every rank in the
specified tail, by a symbolic sum over translations of the fine grid. -/
namespace E612.Odd.Adaptive
open Mesh
set_option maxHeartbeats 3000000

def params : Params := ⟨2848,9,36,65536,33423,553313207425537,1349175853⟩

theorem dimension : Wide.Safe params := by decide +kernel

noncomputable def chart (P : ℕ → ℕ) : Wide.Chart params :=
  ⟨plane P,correction P,plane_limits P,corr_limits P⟩

variable {P : ℕ → ℕ}

theorem transported (anc : Anchor P) (r : Rows P 60) {i j k s p q : ℕ}
    (ht : i+j+k+1+s=2848) (hs : s ≤ 1) (hp : 1 ≤ p) (hp' : p ≤ 36) (hq : 1 ≤ q)
    (hq' : q < 36) (act : permit i j s p q) :
    correction P i (2*(j:ℤ)+s) p - correction P j (2*(k:ℤ)+s) q + (if (q:ℤ)=9 then 0 else 1)
      ≤ (q-9:ℤ)*(65536+Grid.slope (plane P) j (2*(k:ℤ)+s)) := by
  have h := every anc r ht hs
  rw [slope_eq P ht hs,corr_eq h ht hs hp hp',
      corr_eq h.rotate (by omega) hs hq (by omega)]
  have he : ((q:ℤ)=9) ↔ q=9 := by omega
  rw [if_congr he rfl rfl]
  exact (G_rule h).2.2.2 p q hp hp' hq hq' act

theorem chart_ok (anc : Anchor P) (r : Rows P 60) : Wide.Local (chart P) := by
  refine ⟨cycle P,all_slopes anc r,?_⟩
  intro j l u w hj hj' hl hl' hu hu' hw hw' hf
  let i := 2847-j-l/2-l%2
  change j < 2848 at hj'
  change l < 2*(2848:ℤ)-1-2*j at hl'
  change u ≤ 36 at hu'
  change w < 36 at hw'
  change 27*j ≤ 5696*w ∧ (u=36 ∨ 27*(i*w+j*u+l%2*min u w) ≤ 5696*(u*w)) at hf
  have hi : 0 ≤ i := by unfold i; omega
  have act : permit i.toNat j.toNat (l%2).toNat u.toNat w.toNat := by
    unfold permit
    have e₁ : (i.toNat:ℤ)=i := by omega
    have e₂ : (j.toNat:ℤ)=j := by omega
    have e₃ : ((l%2).toNat:ℤ)=l%2 := by omega
    have e₄ : (u.toNat:ℤ)=u := by omega
    have e₅ : (w.toNat:ℤ)=w := by omega
    zify
    simpa only [e₁,e₂,e₃,e₄,e₅] using hf
  have q := transported anc r (i:=i.toNat) (j:=j.toNat) (k:=(l/2).toNat) (s:=(l%2).toNat)
    (p:=u.toNat) (q:=w.toNat) (by unfold i; omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) act
  rw [show (i.toNat:ℤ)=i by omega,show (j.toNat:ℤ)=j by omega,
      show ((l%2).toNat:ℤ)=l%2 by omega,show (u.toNat:ℤ)=u by omega,
      show (w.toNat:ℤ)=w by omega,show 2*((l/2).toNat:ℤ)+l%2=l by omega] at q
  exact q

theorem verified_claim (anc : Anchor P) (r : Rows P 60) {n : ℕ} (hn : 553313207425537 ≤ n) :
    Claim n (9*(3*n-1)) := Wide.claim (chart_ok anc r) dimension hn

end E612.Odd.Adaptive
