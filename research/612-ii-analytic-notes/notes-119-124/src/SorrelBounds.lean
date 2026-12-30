import SorrelBalance
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

theorem heights (s : Gate T r L x y z R p q w) (d : p+q+w≤3*T) (hq : 3*T<2*q) :
    x≤p*r ∧ x+z≤(p+w)*r ∧
    (2*q-3*T)*x≤p*((2*q-3*T)*r+T-q) ∧
    (2*q-3*T)*(x+z)≤(p+w)*((2*q-3*T)*r+T-q) := by
  have h : T≤q := by have :=s.hq;omega
  have a:=s.hp;have b:=s.hw;have c:=s.hr;have f:=s.hq
  have l : q*x≤p*(2*r*q-y) := by have :=s.e;grind
  have g : q*(x+z)≤(p+w)*(2*r*q-y) := by have :=s.e;have :=s.f;grind
  have pos : 0≤2*r*q-y := by
    by_cases k : 2*r*q-y≤0
    · have :=Int.mul_le_mul_of_nonneg_left k (show 0≤p by omega)
      have :=Int.mul_pos f (show 0<x by have :=s.hx;omega)
      grind
    omega
  have z0 : (2*q-3*T)*(2*r*q-y)≤q*((2*q-3*T)*r+T-q) := by
    have :=Int.mul_le_mul_of_nonneg_right (show p+w≤3*T-q by omega) pos
    rw [show (2*q-3*T)*r+T-q=2*r*q-y-(x+z) by have :=s.t;grind];grind
  have term (X P : Int) (v : q*X≤P*(2*r*q-y)) (jp : 0≤P) :
      X≤P*r ∧ (2*q-3*T)*X≤P*((2*q-3*T)*r+T-q) := by
    have m:=Int.mul_le_mul_of_nonneg_left z0 jp
    have j:=Int.mul_le_mul_of_nonneg_left v (show 0≤2*q-3*T by omega)
    have e : (2*q-3*T)*X≤P*((2*q-3*T)*r+T-q) := by
      apply Int.le_of_mul_le_mul_left _ (show 0<q by omega);grind
    refine ⟨?_,e⟩
    have :=Int.mul_nonneg jp (show 0≤q-T by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<2*q-3*T by omega);grind
  have v:=term x p l (by omega)
  have u:=term (x+z) (p+w) g (by omega)
  exact ⟨v.1,u.1,v.2,u.2⟩

theorem eightBounds (s : Gate 8 r L x y z R p q w) (d : p+q+w≤24) (hr : 26≤r) :
    x≤10*r-25 ∧ x+L≤11*r-31 := by
  have j:=eight s;unfold rank8 at j
  have hp:=s.hp;have hw:=s.hw;have k:=s.lo
  obtain ⟨a,b,e,f⟩:=heights s d (by omega)
  by_cases v : q=13
  · have :=Int.mul_le_mul_of_nonneg_right (show p≤10 by omega) (show 0≤2*r-5 by omega)
    have :=Int.mul_le_mul_of_nonneg_right (show p+w≤11 by omega) (show 0≤2*r-5 by omega)
    rw [v] at e f
    grind
  have :=Int.mul_le_mul_of_nonneg_right (show p≤9 by omega) (show 0≤r by omega)
  have :=Int.mul_le_mul_of_nonneg_right (show p+w≤10 by omega) (show 0≤r by omega)
  omega

theorem nineBounds (s : Gate 9 r L x y z R p q w) (d : p+q+w≤27) (hr : 26≤r) :
    (x≤12*r-60 ∧ x+L≤13*r-67) ∨ (x≤11*r-22 ∧ x+L≤12*r-28) := by
  have j:=nine s;unfold rank9 at j
  have hp:=s.hp;have hw:=s.hw;have k:=s.lo
  obtain ⟨a,b,e,f⟩:=heights s d (by omega)
  by_cases v : q=14
  · have :=Int.mul_le_mul_of_nonneg_right (show p≤12 by omega) (show 0≤r-5 by omega)
    have :=Int.mul_le_mul_of_nonneg_right (show p+w≤13 by omega) (show 0≤r-5 by omega)
    rw [v] at e f
    left;grind
  right
  by_cases v0 : q=15
  · have :=Int.mul_le_mul_of_nonneg_right (show p≤11 by omega) (show 0≤3*r-6 by omega)
    have :=Int.mul_le_mul_of_nonneg_right (show p+w≤12 by omega) (show 0≤3*r-6 by omega)
    rw [v0] at e f
    grind
  have :=Int.mul_le_mul_of_nonneg_right (show p≤10 by omega) (show 0≤r by omega)
  have :=Int.mul_le_mul_of_nonneg_right (show p+w≤11 by omega) (show 0≤r by omega)
  omega
end E612.Sorrel
