import Odd.JointBound
import Odd.JointGlobal
import Odd.ShearFees

namespace E612.Odd.Shear
open Adaptive Mesh
open Joint (Spec Sized Sheet)
set_option maxHeartbeats 3000000
variable {ρ : Spec} {P : ℕ → ℕ}

theorem transported (sz : Sized ρ) (anc : Anchor P) (r : Rows ρ P 60) {i j k s p q : ℕ}
    (ht : i+j+k+1+s=2848) (hs : s ≤ 1) (hp : 1 ≤ p) (hp' : p ≤ 36) (hq : 1 ≤ q)
    (hq' : q < 36) (act : Joint.permit ρ i j s p q) :
    correction ρ P i (2*(j:ℤ)+s) p - correction ρ P j (2*(k:ℤ)+s) q + ρ.credit q
      ≤ ((q:ℤ)-ρ.t)*(65536+Grid.slope (plane P) j (2*(k:ℤ)+s)) := by
  have h := every sz anc r ht hs
  rw [slope_eq P ht hs,corr_eq h ht hs hp hp',
      corr_eq h.rotate (by omega) hs hq (by omega)]
  exact (G_rule h).2.2.2 p q hp hp' hq hq' act

noncomputable def chart (old : Joint.Rows ρ P 60) (sz : Sized ρ) (anc : Anchor P) (r : Rows ρ P 60) : Sheet ρ where
  P := plane P
  G := correction ρ P
  P_bounds := plane_limits P
  G_bounds := corr_limits ρ P
  cyclic := cycle P
  slope := Joint.all_slopes sz anc old
  transfer := by
    intro j l u w hj hj' hl hl' hu hu' hw hw' hf
    let i := 2847-j-l/2-l%2
    have hi : 0 ≤ i := by unfold i; omega
    have act : Joint.permit ρ i.toNat j.toNat (l%2).toNat u.toNat w := by
      unfold Joint.permit
      have e₁ : (i.toNat:ℤ)=i := by omega
      have e₂ : (j.toNat:ℤ)=j := by omega
      have e₃ : ((l%2).toNat:ℤ)=l%2 := by omega
      have e₄ : (u.toNat:ℤ)=u := by omega
      zify
      simp only [e₁,e₂,e₃,e₄]
      exact hf
    have q := transported sz anc r (i:=i.toNat) (j:=j.toNat) (k:=(l/2).toNat)
      (s:=(l%2).toNat) (p:=u.toNat) (q:=w)
      (by unfold i; omega) (by omega) (by omega) (by omega) hw hw' act
    rw [show (i.toNat:ℤ)=i by omega,show (j.toNat:ℤ)=j by omega,
        show ((l%2).toNat:ℤ)=l%2 by omega,show (u.toNat:ℤ)=u by omega,
        show 2*((l/2).toNat:ℤ)+l%2=l by omega] at q
    exact q

/-- The centre of the band is affine in the row index. The identity
k-i=l+j-2847 is valid in both orientations of a unit triangle. -/
def Fitted (T : Sheet ρ) : Prop :=
  ∀ {j l : ℤ} {w : ℕ}, 0 ≤ j → j < 2848 → 0 ≤ l → l < 5695-2*j →
    1 ≤ w → w < ρ.t → j ≤ Joint.single ρ w →
    let m := (spanCost ρ:ℤ)+((ρ.t:ℤ)-w)*33423
    let z := (ρ.budget:ℤ)+ρ.credit w
    let y := (l+j-2847)*rate ρ
    2*T.G j l w ≤ m+z+y ∧
      z+2*((ρ.t:ℤ)-w)*(65536+Grid.slope T.P j l)+y ≤ m+2*T.G j l w

theorem fitted (old : Joint.Rows ρ P 60) (sz : Sized ρ) (anc : Anchor P) (r : Rows ρ P 60) :
    Fitted (chart old sz anc r) := by
  intro j l w hj hj' hl hl' hw hw' hf
  let i := 2847-j-l/2-l%2
  have hi : 0 ≤ i := by unfold i; omega
  have eq : i.toNat+j.toNat+(l/2).toNat+1+(l%2).toNat=2848 := by unfold i;omega
  have hb : (l%2).toNat ≤ 1 := by omega
  have h := every sz anc r eq hb
  have h' := h.rotate
  have u := G_band h' w hw hw' (by omega)
  have ht := sz.2.1
  have ce := corr_eq h' (by omega) hb hw (by omega)
  have se := slope_eq P eq hb
  have a : (j.toNat:ℤ)=j := by omega
  have b : 2*((l/2).toNat:ℤ)+((l%2).toNat:ℤ)=l := by omega
  rw [a,b] at ce se
  dsimp only [chart]
  rw [ce,se]
  have op : (l+j-2847)*rate ρ = (((l/2).toNat:ℤ)-i.toNat)*rate ρ := by
    congr 1
    unfold i
    omega
  rw [op]
  constructor <;> linarith only [u.1,u.2]

end E612.Odd.Shear
