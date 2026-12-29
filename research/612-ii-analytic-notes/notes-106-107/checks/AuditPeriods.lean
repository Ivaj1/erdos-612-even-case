import CedarFinal
import JuniperClose

/- Checks of the stated implications. Arbitrary periods, including 1 and 2,
   use the same local inequalities, without a separate bound on their length. -/
namespace E612.PeriodChecks
open Large HalfCore Quoin Cedar Juniper

theorem cycleFromClear {r t h : Int} {W : Cost} {n : Nat} {f : Nat → Pt}
    (H : Range r t) (q : Slim r t) (z : 0 ≤ h) (c : Clear r t h W)
    (pos : 0 < n) (period : ∀ i, f (i+n) = f i) (contacts : line r t f) :
    r*t*(n:Int) ≤ total (fun i => (f i).a) 0 n := by
  obtain ⟨N, law⟩ := (remove H z).mpr c
  obtain ⟨M, high⟩ := tag z r t N
  have good (i : Nat) : Good r t (f i) := by
    have g := (contacts (i+n-1)).1
    rwa [show i+n-1+1 = i+n by omega, period] at g
  have periodic : per n (fun j => (f j).a) := fun j => congrArg Pt.a (period j)
  have wrap : ledger r t W M f (0+n) = ledger r t W M f 0 := by
    unfold ledger
    rw [show 0+n+1 = 0+1+n by omega, show 0+n+2 = 0+2+n by omega,
        show 0+n+3 = 0+3+n by omega, period, period, period]
  have e := totalCost H q law z high contacts good 0 n
  rw [wrap, around periodic, Int.mul_comm t r] at e
  omega

theorem nine {r : Int} (hr : 16 ≤ r) :
    ¬ Counter r 9 ↔ ∃ W, Beach.smooth W ∧ Clear r 9 14 W :=
  (Birch.allNine (by omega)).trans (Juniper.critical hr)

theorem twelve :
    ¬ Counter 12 10 ↔ ∃ W, Beach.smooth W ∧ Clear 12 10 15 W :=
  Birch.atTwelve.trans Juniper.exceptional

theorem noClearTen {r h : Int} (hr : 130 ≤ r) (z : 0 ≤ h) (W : Cost) :
    ¬ Clear r 10 h W := by
  have H : Range r 10 := ⟨by omega, by decide⟩
  have q : Slim r 10 := by
    have := Int.mul_nonneg (show 0 ≤ r-130 by omega) (show 0 ≤ r by omega)
    unfold Slim
    grind
  intro c
  obtain ⟨N, law⟩ := (remove H z).mpr c
  exact settled H q law z (Fir.ten hr)

theorem deficit {r D G k delta : Int}
    (close : 14*k = 30*r-24-2*D) (balance : 3*delta = 9+2*G-k)
    (margin : 0 ≤ D+14*G-15*r+74) :
    21*delta = D+14*G-15*r+75 ∧ 1 ≤ delta := by omega

#print axioms cycleFromClear
#print axioms nine
#print axioms twelve
#print axioms noClearTen
#print axioms deficit
end E612.PeriodChecks
