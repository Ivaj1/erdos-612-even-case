import CoastTest
namespace E612.Coast
open Mid
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c : Int}

open Seams Spine Ledger Spacing Loop
variable {a u : Ledger.Seq} {i j' n' k' : Nat} {P F : Price} {g : Charge} {K : Int}


theorem passChain (l : small r K P) (v : heavy r K P)
    (d : Word r a u) (t : chain r a i k') :
    P (a (i+3*k'+1)) (a (i+3*k'))-P (a (i+1)) (a i)≤K*rent u i (3*k') := by
  induction k' generalizing i with
  | zero => simp [rent,HalfCore.total]
  | succ k' ih =>
    obtain ⟨e,f,b⟩ := peel t
    have m := pay l v (physical (cut d e f))
    have h := ih b
    rw [show 3*(k'+1)=3+3*k' by omega,splice,three,←Nat.add_assoc]
    rw [show i+3+1=i+4 by omega] at h
    grind

theorem settleNew (hk : 0<K) (b : bank r K P) (l : small r K P) (v : heavy r K P)
    (d : Word r a u) (t : chain r a i k') : 0≤Sweep.paid r a u i k' := by
  have hr := d.hr
  have h := Int.mul_le_mul_of_nonneg_left (passChain l v d t)
    (show 0≤denom r by unfold denom;omega)
  have f : Ledger.mark r a i := by simpa using t 0 (by omega)
  have g := t k' (by omega)
  have b0 := (b (d.ha (i+1)) (d.ha i) f).1
  have b1 := (b (d.ha (i+3*k'+1)) (d.ha (i+3*k')) g).2
  apply Int.le_of_mul_le_mul_left (a:=K) _ hk
  unfold Sweep.paid leftArm rightArm
  grind

theorem globalBound (hk : 0<K) (b : bank r K P) (l : small r K P) (v : heavy r K P)
    (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (pa : HalfCore.per n' a) (pu : HalfCore.per n' u) :
    9*r*n'≤HalfCore.total a 0 n' := by
  by_cases h : HalfCore.total a 0 n'<9*r*n'
  · obtain ⟨s⟩ := Spine.scaleExists hr
    obtain ⟨i,f,m,z,t⟩ := Spine.fromChecks s hr ha hu tr cc pa pu h
    have d := Balance.fromPhysical hr ha hu tr cc
    exact False.elim (Int.not_lt.mpr (settleNew hk b l v d t.route.middle) (Sweep.negative d t))
  omega


theorem gatedBound (hk : 0<K) (b : bank r K P) (l : small r K P) (f : reduced r K P)
    (g : narrow r K P)
    (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (pa : HalfCore.per n' a) (pu : HalfCore.per n' u) :
    9*r*n'≤HalfCore.total a 0 n' :=
  globalBound hk b l (applyGates f g) hr ha hu tr cc pa pu
end E612.Coast
