import Tent
import Gaps
/-! Positive result for t=3. The old cycle assembly is used directly. -/
namespace E612.Three
open Seams Mixed Charges Ledger
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C H : Int}

theorem tightAt (hr : 16≤r) (ha : 1≤A) (hb : 1≤B)
    (h : A≤3*r-6) (b : B≤3*r-6) : tent r A B=13*(A-B) := by
  unfold tent wedge rim
  split <;> omega

theorem under (s : Step r L x y z R p q w) (m : p+q+w<27)
    (ip : 3∣p) (iq : 3∣q) (iw : 3∣w) :
    tent r R z-tent r x L≤48*(p+q+w-27)-3*max 0 (q-9) := by
  have q0 := (peak s m).1
  have e := s.hp; have h := s.hw; have hr := s.hr
  have a := s.left; have b := s.right
  have c := s.triple; have d := s.first; have f := s.last
  have g : (q=15 ∧ p=3 ∧ (w=3 ∨ w=6)) ∨
      (q=15 ∧ p=6 ∧ w=3) ∨ (q=18 ∧ p=3 ∧ w=3) := by omega
  have k : x≤3*r-6 ∧ z≤3*r-6 := by
    rcases g with ⟨rfl,rfl,rfl|rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  rw [tightAt hr s.hR s.hz (by omega) k.2,tightAt hr s.hx s.hL k.1 (by omega)]
  omega

theorem allSteps (s : Step r L x y z R p q w)
    (ip : 3∣p) (iq : 3∣q) (iw : 3∣w) :
    r*(tent r R z-tent r x L) ≤48*cost r p q w := by
  have e := s.hp; have f := s.hw; have h := s.hr
  have key : tent r R z-tent r x L≤48*(p+q+w-27)-3*max 0 (q-9) := by
    rcases (show p+q+w<27 ∨ p+q+w=27 ∨ 30≤p+q+w by omega) with l|l|l
    · exact under s l ip iq iw
    · have := (minimum_cap s).1 (by omega)
      have := idle s l (by omega) (by omega) (by omega)
      omega
    exact rough s (by omega) (by omega) l
  have := Int.mul_le_mul_of_nonneg_left key (show 0≤r by omega)
  have := Seams.nn (show 0≤r-16 by omega) (show 0≤max 0 (q-9) by omega)
  unfold cost
  grind

def price (r A B : Int) : Rat := -((r*tent r A B:Int):Rat)/4
variable {a u : Ledger.Seq} {n : Nat}
theorem cover (s : Word r a u) (e : ∀ i, 3∣u i) : Covered r a u (price r) := by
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
  have := Rat.intCast_le_intCast.mpr (allSteps z (e _) (e _) (e _))
  unfold price
  grind

theorem multiples (s : Word r a u) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (e : ∀ i, 3∣u i) : 9*r*n≤HalfCore.total a 0 n := by
  have z := Cycle.from_price s (cover s e) pa pu
  rw [Excursion.convert] at z
  apply Rat.intCast_le_intCast.mp
  grind
end E612.Three
