import AspenArea
import AspenExact
import AspenTotal
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


theorem push (hr : 200≤r) (e : 547500000*r<3000*h+area r h (56000*r)) (v : b*r≤h) :
    next b*r≤h := by
  have y:=integral hr v
  have w:=Int.mul_le_mul_of_nonneg_right (Int.ediv_mul_le (-due b) (show (3000:Int)≠0 by omega))
    (show 0≤r by omega)
  unfold next;grind

theorem scalar (hr : 200≤r) : Scalar r := by
  intro h l t
  by_cases e : 547500000*r<3000*h+area r h (56000*r)
  · have a (b:Int) (n:Nat) (v : b*r≤h) : climb b n*r≤h := by
      induction n with
      | zero => exact v
      | succ n ih => exact push hr e ih
    have e0:=a 0 8 (by omega)
    rw [cell0] at e0
    have e1:=a _ 8 e0
    rw [cell1] at e1
    have e2:=a _ 8 e1
    rw [cell2] at e2
    have e3:=a _ 8 e2
    rw [cell3] at e3
    have e4:=a _ 8 e3
    rw [cell4] at e4
    have e5:=a _ 8 e4
    rw [cell5] at e5
    have e6:=a _ 8 e5
    rw [cell6] at e6
    have e7:=a _ 8 e6
    rw [cell7] at e7
    have e8:=a _ 3 e7
    rw [cell8] at e8
    omega
  omega

open HalfCore
variable {aa uu : HalfCore.Seq} {n : Nat}
theorem byPairs (hr : 200≤r) (s : Harbor.Word 8 r aa uu) (pa : per n aa) (pu : per n uu) :
    8*r*n≤total aa 0 n := mean hr (scalar hr) s pa pu

theorem eight (hr : 200≤r) (pos : 0<n) (pa : per n aa) (pu : per n uu)
    (ha : ∀ i, 1≤aa i) (hu : ∀ i, 0<uu i)
    (tr : ∀ i, aa i+aa (i+1)+aa (i+2)=8*(3*r-1)+uu (i+1))
    (cc : Checks r aa uu) : 8*r*n≤total aa 0 n :=
  fromScalar hr (scalar hr) pos pa pu ha hu tr cc

end E612.Aspen
