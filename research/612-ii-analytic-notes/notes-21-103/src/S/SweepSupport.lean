import SweepSurface
namespace E612.Sweep
open Seams Spine Ledger Spacing Loop
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r v w b t l : Int} {i j k n : Nat} {a u : Ledger.Seq} {ws : List Int}

open Mixed
variable {A B : Int}
theorem covered (hr : 16≤r) (ha : 1≤A) (hb : 1≤B) (t : lit r A B) :
    denom r*credit r A B ≤4044300*arm r A B := by
  have q0 : credit r A B + 21232575≤161772*room2 r A B := by
    unfold credit shelter outer1 outer2 room2;unfold lit at t;omega
  have m : 2*(A-B)≤27*r-9-room2 r A B-3*B := by unfold room2;omega
  have b := (pressure hr ha hb t).1
  have o : r*max 0 (room2 r A B-30)≤Mixed.reserve r A B := by unfold Mixed.reserve;omega
  have e : 11*r-12*B≤Mixed.reserve r A B := by unfold Mixed.reserve;omega
  have norm : 0<denom r := by unfold denom;omega
  have := Int.mul_le_mul_of_nonneg_left q0 (show 0≤denom r by omega)
  have := Seams.nn (show 0≤r by omega) (show 0≤max 0 (room2 r A B-30) by omega)
  have := Seams.nn (show 0≤r by omega)
    (show 0≤30+max 0 (room2 r A B-30)-room2 r A B by omega)
  unfold denom arm at *
  grind

theorem through (s : Word r a u) (b : chain r a i k) (h : light u i k) :
    credit r (a (i+3*k+1)) (a (i+3*k))-credit r (a (i+1)) (a i) ≤4044300*rent u i (3*k) ∧
    credit r (a i) (a (i+1))-credit r (a (i+3*k)) (a (i+3*k+1)) ≤4044300*rent u i (3*k) := by
  induction k generalizing i with
  | zero => simp [rent,HalfCore.total]
  | succ k ih =>
    obtain ⟨l,f,b'⟩ := peel b
    have e : 27≤u (i+1)+u (i+2)+u (i+3) := by simpa using h 0 (by omega)
    have y := cut s l f
    have := Sweep.carry y e
    have := Sweep.carry (Seams.flip y) (by omega)
    have v := ih b' (by
      intro j w;rw [show i+3+3*j=i+3*(j+1) by omega];exact h _ (by omega))
    rw [show 3*(k+1)=3+3*k by omega,splice,three,←Nat.add_assoc]
    rw [show i+3+1=i+4 by omega] at v
    omega

def offered (r x B : Int) := max (4044300*feeAt r x B) (42700*credit r x B)

theorem frontSide (s : Word r a u) (b : chain r a i k) (h : light u i k) (e : gate r a (i+3*k)) :
    denom r*offered r (a (i+3*k+1)) (a (i+3*k)) ≤
      4044300*42700*(leftArm r a i+denom r*rent u i (3*k)) := by
  have v := Loop.left s b h e
  have g := (through s b h).1
  have z := covered s.hr (s.ha (i+1)) (s.ha i) (by simpa [mark] using b 0 (by omega))
  have norm : 0≤denom r := by have := s.hr;unfold denom;omega
  have := Int.mul_le_mul_of_nonneg_left g norm
  unfold offered leftArm frontPay at *
  rw [Int.max_def];split <;> grind

theorem backSide (s : Word r a u) (b : chain r a i k) (h : light u i k) (e : gate r a i) :
    denom r*offered r (a i) (a (i+1)) ≤
      4044300*42700*(rightArm r a (i+3*k)+denom r*rent u i (3*k)) := by
  have v := Loop.right s b h e
  have g := (through s b h).2
  have j := b k (by omega);unfold mark lit at j
  have z := covered s.hr (s.ha (i+3*k)) (s.ha (i+3*k+1)) (by unfold lit;omega)
  have norm : 0≤denom r := by have := s.hr;unfold denom;omega
  have := Int.mul_le_mul_of_nonneg_left g norm
  unfold offered rightArm backPay at *
  rw [Int.max_def];split <;> grind

end E612.Sweep
