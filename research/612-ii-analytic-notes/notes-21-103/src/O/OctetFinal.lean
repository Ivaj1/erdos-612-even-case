import OctetCycle
import HalfCore
namespace E612.Octet
open HalfCore
set_option maxHeartbeats 3400000
variable {r t : Int} {a u : HalfCore.Seq} {n : Nat}

theorem eight {φ : Price} (bill : transfer r φ) (hr : 1000≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=8*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*8*n≤total a 0 n := by
  have s := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Word r a u :=
    ⟨by omega,ha,fun _ => hu _,fun i => by have := tr i;omega,s.pair⟩
  have h := mean (n:=n) bill a0 pa pu
  have integral (j m : Nat) : Cycle.sum m (fun i => widths a (j+i))=(total a j m:Rat) := by
    induction m with
    | zero => simp [Cycle.sum,total]
    | succ m ih =>
      rw [Cycle.succ,ih,join a j m 1]
      simp only [total,widths];grind
  have k := integral 0 n
  simp only [Nat.zero_add] at k
  rw [k] at h
  exact Rat.intCast_le_intCast.mp (by grind)

end E612.Octet
