import Thirds
import Twos
/-! Direct application at the original width and contact hypotheses. -/
namespace E612.Three
open Seams Mixed Charges Ledger
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C H : Int}

open HalfCore
variable {a u : HalfCore.Seq} {n : Nat}
def lift3 (a : HalfCore.Seq) (j : Nat) := 3*a j

theorem lifted (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=3*(3*r-1)+u (i+1))
    (cc : Checks r a u) : Word r (lift3 a) (lift3 u) := by
  refine ⟨hr,fun i=>?_,fun i=>?_,fun i=>?_,fun i=>?_⟩
  · have := ha i; unfold lift3; omega
  · have := hu (i+1); unfold lift3; omega
  · have := tr i; unfold lift3; omega
  obtain ⟨m,l,f,h,k⟩ := cc i
  have t : 1≤m := by
    by_cases g : m≤0
    · have := Int.mul_nonneg (show 0≤ -m by omega) (Int.le_of_lt (hu (i+1)))
      have := ha (i+1)
      grind
    omega
  refine ⟨m,⟨t,?_,?_⟩,h,?_⟩
  · unfold lift3; grind
  · unfold lift3; grind
  unfold lift3
  have aux (x y z : Int) : max 0 (3*x-y*(3*z))=3*max 0 (x-y*z) := by
    rw [show 3*x-y*(3*z)=3*(x-y*z) by grind]
    omega
  rw [aux,aux]
  grind

theorem three (hr : 16≤r) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=3*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*3*n≤total a 0 n := by
  have l := lifted hr ha hu tr cc
  have e := multiples (n:=n) l (by intro i; unfold lift3; rw [pa])
    (by intro i; unfold lift3; rw [pu]) (fun i => ⟨u i,rfl⟩)
  have v (j k : Nat) : total (lift3 a) j k=3*total a j k := by
    induction k generalizing j with
    | zero => simp [total]
    | succ k ih =>
      rw [total,total,ih]
      unfold lift3; omega
  rw [v] at e; grind

theorem firstThree {t : Int} (hr : 2≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i) (ht : 1≤t)
    (which : t≤2 ∨ (t=3 ∧ 16≤r))
    (tr : ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*t*n≤total a 0 n := by
  rcases which with l|⟨rfl,l⟩
  · exact Twos.small ⟨fromChecks hr pos pa pu hu tr cc,ha⟩ ht l
  exact three l pa pu ha hu tr cc
end E612.Three
