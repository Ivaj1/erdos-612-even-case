import ShoalGlue
namespace E612.Shoal
open Bridge Hill Bank Shore
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D : Int} {n k i j : Nat} {a b t : Series}

open HalfCore
theorem witness (hr : 16≤r) (pos : 0<n) (pa : per n a) {u : Series} (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (bad : HalfCore.total a 0 n<r*9*n) :
    ∃ k x y t, Normal r k x y t ∧
      (∃ Z C R p q w N, problem r (x 0) (y 0) (y k) (x k) Z C R p q w (mass x y t k) N) ∧
      (∀ i j, i≤j → j+1<k → (∀ l, i≤l → l≤j+1 → 14≤t l) →
        (∀ l, i≤l → l≤j → (mode x y t l).fee≤1) → changeRun r x y t i j 2115) := by
  obtain ⟨k,x,y,t,s,c⟩:=Shore.witness hr pos pa pu ha hu tr cc bad
  exact ⟨k,x,y,t,s,c,fun _ _ => assembled hr s⟩
end E612.Shoal
