import ShiftParts
namespace E612.Shift
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int}

open Seams Spine Ledger Spacing Loop
variable {a u : Ledger.Seq} {i n k : Nat} {P : Shift.Price}

theorem chainSum (hr : 4600≤r) (f : divided r P)
    (d : Word r a u) (t : chain r a i k) :
    P (a (i+3*k+1)) (a (i+3*k))-P (a (i+1)) (a i)≤(denom r:Rat)*↑(rent u i (3*k)) := by
  induction k generalizing i with
  | zero => simp [rent,HalfCore.total];grind
  | succ k ih =>
    obtain ⟨e,g,b⟩ := peel t
    have z := physical (cut d e g)
    have m := interval z hr (f z)
    have h := ih b
    rw [show 3*(k+1)=3+3*k by omega,splice,three,←Nat.add_assoc]
    rw [show i+3+1=i+4 by omega] at h
    unfold target cost at m
    grind

theorem amortize (hr : 4600≤r) (v : computed r P) (f : divided r P)
    (d : Word r a u) (t : chain r a i k) : 0≤Sweep.paid r a u i k := by
  have h:=chainSum hr f d t
  have h0 : Ledger.mark r a i := by simpa using t 0 (by omega)
  have h1 := t k (by omega)
  have b0 := (Shift.bank hr v (d.ha (i+1)) (d.ha i) h0).1
  have b1 := (Shift.bank hr v (d.ha (i+3*k+1)) (d.ha (i+3*k)) h1).2
  unfold Sweep.paid leftArm rightArm
  apply Rat.intCast_nonneg.mp
  grind

theorem lower (hr : 4600≤r) (v : computed r P) (f : divided r P)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (pa : HalfCore.per n a) (pu : HalfCore.per n u) :
    9*r*n≤HalfCore.total a 0 n := by
  have h0 : 16≤r := by omega
  by_cases h : HalfCore.total a 0 n<9*r*n
  · obtain ⟨s⟩ := Spine.scaleExists h0
    obtain ⟨i,l,m,z,t⟩ := Spine.fromChecks s h0 ha hu tr cc pa pu h
    have d := Balance.fromPhysical h0 ha hu tr cc
    exact False.elim (Int.not_lt.mpr (amortize hr v f d t.route.middle) (Sweep.negative d t))
  omega
end E612.Shift
