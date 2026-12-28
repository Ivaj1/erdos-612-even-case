import FourGeo
/-! Compare active pieces one at a time; no polyhedral subdivision. -/
namespace E612.Fours
open Seams Mixed Charges Ledger
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C H : Int}
variable {c : Int}

def base (r : Int) := if r<40 then (40:Int) else 16
def strip (r A B : Int) := (base r)*(A-B)
def bar (r B : Int) := 60*max 0 (25*r-35-6*B)
def hood (r A B : Int) := 95*max 0 (27*r-39-2*A-4*B)
def cap (r A B : Int) := 95*max 0 (27*r-39-2*A-2*B)
def face (r A B : Int) :=
  min (520*(A-B)) (min (strip r A B+bar r B) (strip r A B+hood r A B))
def wedge (r A B : Int) := min (face r A B) (cap r A B)
def tent (r A B : Int) := if B≤A then wedge r A B else -wedge r B A

theorem limits (r : Int) (h : B≤A) :
    0≤wedge r A B ∧ wedge r A B≤520*(A-B) ∧ wedge r A B≤cap r A B := by
  have p : 0≤strip r A B := by unfold strip base; split <;> omega
  have e : 0≤hood r A B := by unfold hood; omega
  have b : 0≤bar r B := by unfold bar; omega
  have c : 0≤cap r A B := by unfold cap; omega
  unfold wedge face; omega

theorem safe (hr : 16≤r) (ha : 1≤A) (hb : 1≤B) :
    -160*reserve r B A≤r*tent r A B ∧ r*tent r A B≤160*reserve r A B := by
  have bnd (X Y : Int) (p : 1≤X) (q : 1≤Y) :
      r*cap r X Y≤160*reserve r X Y := by
    have e : cap r X Y ≤ 160*max 0 (room2 r X Y-30) := by unfold cap room2; omega
    have := Seams.nn (show 0≤r by omega) (show 0≤160*max 0 (room2 r X Y-30)-cap r X Y by omega)
    have g : r*max 0 (room2 r X Y-30)≤reserve r X Y := by unfold reserve; omega
    grind
  have s := bnd A B ha hb
  have t := bnd B A hb ha
  rw [show cap r B A=cap r A B by unfold cap; omega] at t
  have e : -cap r A B≤tent r A B ∧ tent r A B≤cap r A B := by
    unfold tent
    split
    · have := limits r (show B≤A by omega); omega
    have := limits r (show A≤B by omega)
    unfold cap at *
    omega
  have := Int.mul_le_mul_of_nonneg_left e.1 (show 0≤r by omega)
  have := Int.mul_le_mul_of_nonneg_left e.2 (show 0≤r by omega)
  grind

theorem oneLess (hr : 16≤r) (h : B≤A) (g : Gate r A B) : wedge r A B=face r A B := by
  have xs : strip r A B≤40*(A-B) := by unfold strip base; split <;> omega
  have p : strip r A B≤cap r A B := by
    unfold strip base cap
    unfold Gate at g
    split <;> omega
  have b : strip r A B+hood r A B≤cap r A B ∨ strip r A B+bar r B≤cap r A B := by
    unfold Gate at g
    rcases g.2.2 with y|y
    · left; unfold hood cap at *; omega
    right; unfold bar cap at *; omega
  unfold wedge face; omega

theorem twoLess (hr : 16≤r) (h : B≤A) (g : Gate r A B)
    (e : 3*(A+B)≤25*r-35) (p : 190*A+20*B≤1065*r-1605) :
    wedge r A B=min (520*(A-B)) (strip r A B+60*(25*r-35-6*B)) := by
  have f : bar r B≤hood r A B := by unfold bar hood; omega
  have b : bar r B=60*(25*r-35-6*B) := by unfold bar; omega
  rw [oneLess hr h g]
  unfold face
  omega

theorem threeLess (hr : 16≤r) (h : B≤A) (g : Gate r A B)
    (e : 3*(A+B)≤25*r-35) (p : 190*A+20*B≤1065*r-1605)
    (f : 480*A-120*B≤1500*r-2100 ∧ (40≤r → 504*A-144*B≤1500*r-2100)) :
    wedge r A B=520*(A-B) := by
  rw [twoLess hr h g e p]
  unfold strip base
  split <;> omega

theorem both (s : Step r L x y z R p q w) (m : p+q+w≤27)
    (pp : 4≤p) (ww : 4≤w) :
    Gate r x L ∧ Gate r L x := by
  have a := gate s m pp ww; have b := gate (flip s) (by omega) ww pp
  have c := s.left; have d := s.right
  have h := (minimum_cap s).1 m
  unfold Gate at *
  omega

theorem middle (s : Step r L x y z R p q w) (m : p+q+w≤26)
    (pp : 4≤p) (ww : 4≤w) :
    tent r x L=if L≤x then min (520*(x-L)) (strip r x L+60*(25*r-35-6*L))
      else -(min (520*(L-x)) (strip r L x+60*(25*r-35-6*x))) := by
  have g := both s (by omega) pp ww
  obtain ⟨a,b⟩ := innerGate s m pp ww
  have c := (innerGate (flip s) (by omega) ww pp).2
  have f := s.left; have l := s.right
  have h := (minimum_cap s).1 (by omega)
  unfold tent
  split
  · exact twoLess s.hr (by omega) g.1 a b
  rw [twoLess s.hr (show x≤L by omega) g.2 (by omega) (by omega)]

theorem inside (s : Step r L x y z R p q w) (m : p+q+w≤25)
    (pp : 4≤p) (ww : 4≤w) : tent r x L=520*(x-L) := by
  have g := both s (by omega) pp ww
  obtain ⟨a,b⟩ := innerGate s (by omega) pp ww
  have c := (innerGate (flip s) (by omega) ww pp).2
  have e := deep s m pp ww
  have e' := deep (flip s) (by omega) ww pp
  have f := s.left; have l := s.right
  have h := (minimum_cap s).1 (by omega)
  unfold tent
  split
  · exact threeLess s.hr (by omega) g.1 a b e
  rw [threeLess s.hr (show x≤L by omega) g.2 (by omega) (by omega) (by omega)]
  omega
end E612.Fours
