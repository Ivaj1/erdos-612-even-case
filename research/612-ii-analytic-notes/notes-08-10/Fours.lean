import FourSteps
import Gaps
namespace E612.Fours
open Seams Mixed Charges Ledger
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C H : Int}
variable {c : Int}

theorem allSteps (s : Step r L x y z R p q w)
    (keep : (4≤p ∧ 4≤w) ∨ 31≤p+q+w) :
    r*(tent r R z-tent r x L) ≤1920*cost r p q w := by
  have hr := s.hr
  unfold cost
  by_cases z' : 28≤p+q+w
  · have d := upper s z' keep
    have := Int.mul_le_mul_of_nonneg_left d (show 0≤r by omega)
    have := Seams.nn (show 0≤r-16 by omega) (show 0≤max 0 (q-9) by omega)
    grind
  have big := (minimum_cap s).1 (by omega)
  have j : tent r R z-tent r x L≤1920*(p+q+w-27)-base r*(3*(q-9)) := by
    by_cases t : p+q+w=27
    · have := neutral s t (by omega) (by omega)
      grind
    exact down s (by omega) (by omega) (by omega)
  have jt := Int.mul_le_mul_of_nonneg_left j (show 0≤r by omega)
  have m := Seams.nn (show 0≤r-16 by omega) (show 0≤q-9 by omega)
  unfold base at jt
  split at jt
  · grind
  have := Seams.nn (show 0≤r-40 by omega) (show 0≤q-9 by omega)
  grind

def admissible (r : Int) (a u : Ledger.Seq) :=
  ∀ j, mark r a j → mark r a (j+3) →
   (4≤u (j+1) ∧ 4≤u (j+3)) ∨ 31≤u (j+1)+u (j+2)+u (j+3)
def price (r A B : Int) : Rat := -((r*tent r A B:Int):Rat)/160
variable {a u : Ledger.Seq} {n : Nat}
theorem cover (s : Word r a u) (e : admissible r a u) : Covered r a u (price r) := by
  constructor
  · intro A B ha hb l
    have f := safe s.hr ha hb
    have := Rat.intCast_le_intCast.mpr f.1
    have := Rat.intCast_le_intCast.mpr f.2
    unfold price
    grind
  intro j l f
  have v := s.triple j; have w := s.triple (j+1); have t := s.triple (j+2)
  have b := Ledger.pair s (j+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at w t b
  have z : Step r (a j) (a (j+1)) (a (j+2)) (a (j+3)) (a (j+4))
        (u (j+1)) (u (j+2)) (u (j+3)) :=
    ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu j,s.hu (j+1),s.hu (j+2),
      w,by omega,by omega,Ledger.pair s j,by grind,l,f⟩
  have := Rat.intCast_le_intCast.mpr (allSteps z (e j l f))
  unfold price
  grind

theorem four (s : Word r a u) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (e : admissible r a u) : 9*r*n≤HalfCore.total a 0 n := by
  have z := Cycle.from_price s (cover s e) pa pu
  rw [Excursion.convert] at z
  apply Rat.intCast_le_intCast.mp
  grind
end E612.Fours
