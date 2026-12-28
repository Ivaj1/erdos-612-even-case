import Aggregate
namespace E612.Spacing
open Seams Ledger Spine
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z p q v w : Int}
variable {a u : Ledger.Seq} {i j k n m : Nat}

/- A chain may be split at arbitrary marked cuts. Nonnegative flanks
   contribute at least one unit per step with strict integer surplus. -/
inductive Plan (r : Int) (a u : Ledger.Seq) : Nat → Nat → Int → Prop
| single {i k : Nat} {b : Int} (p : minimum r a u i k b) : Plan r a u i k b
| higher {i k : Nat} (p : ∀ j, j<k → 28≤u (i+3*j+1)+u (i+3*j+2)+u (i+3*j+3)) :
    Plan r a u i k (4*(k:Int))
| join {i k m : Nat} {b c : Int} (left : Plan r a u i k b) (right : Plan r a u (i+3*k) m c) :
    Plan r a u i (k+m) (b+c)

theorem higher (p : ∀ j, j<k → 28≤u (i+3*j+1)+u (i+3*j+2)+u (i+3*j+3)) :
    (k:Int)≤rent u i (3*k) := by
  induction k generalizing i with
  | zero => simp [rent,HalfCore.total]
  | succ k ih =>
    have f := p 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at f
    have t : (k:Int)≤rent u (i+3) (3*k) := by
      apply ih
      intro j l
      rw [show i+3+3*j=i+3*(j+1) by omega]
      exact p _ (by omega)
    rw [show 3*(k+1)=3+3*k by omega,splice,three]
    omega

theorem book {b : Int} (s : Word r a u) (c : chain r a i k) (p : Plan r a u i k b) :
    b≤4*rent u i (3*k) := by
  induction p with
  | single v => exact crop s c v
  | higher v => have := higher v; omega
  | @join i k m b c' f g ih jh =>
    have y : chain r a i k := fun j h => c _ (by omega)
    have := ih y
    have u1 := jh (segment c (by omega))
    rw [show 3*(k+m)=3*k+3*m by omega,splice]
    omega

theorem funded (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (d : HalfCore.per n a) (c : HalfCore.per n u)
    (F : Ledger.Seq) (fp : HalfCore.per n F)
    (check : ∀ i k m, span k m≤n → Block r a i k m → fresh r a i →
      ∃ b e, Plan r a u i k b ∧ credit r a (i+3*k) m e ∧ F (i+span k m)-F i ≤ b+e) :
    9*r*n≤HalfCore.total a 0 n := by
  by_cases z : HalfCore.total a 0 n<9*r*n
  · have w := Balance.fromPhysical hr ha hu tr cc
    obtain ⟨i,k,m,b,h,pre,f⟩ := findBlock hr ha hu tr cc d c F fp z
    obtain ⟨v,t,g,j,y⟩ := check i k m b h pre
    have := book w h.stalk g
    have := gapPaid w h.gap j
    unfold span at *
    rw [splice] at f
    omega
  omega
end E612.Spacing
