import PiersMinor
namespace E612.Piers
open E612.Dock (Step cost lit low flip)
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


def rare (r x y z p q w : Int) : Prop :=
  r=3 ∧ q=9 ∧ w=1 ∧
    ((p=10 ∧ x=22 ∧ y=34 ∧ z=1) ∨ (p=10 ∧ x=21 ∧ y=34 ∧ z=2) ∨
     (p=11 ∧ x=20 ∧ y=35 ∧ z=2) ∨ (p=12 ∧ x=19 ∧ y=36 ∧ z=2))

theorem pin (s : Window r L x y z R p q w) (d : fine r p q w y z<0) : rare r x y z p q w := by
  have j := enough s;have e:=s.stop;have a:=s.mark;unfold lit at e a
  have hw:=s.hw;have h:=s.triple;have :=s.left;have :=s.right;have :=s.hx;have :=s.hz
  have h0 :=s.hr;have :=s.first;have :=s.last
  rcases (show r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl
  · obtain ⟨rfl,h1,h2,l1,l2,l3⟩ := narrow3 s d
    simp [fine,margin,edgeLine] at d
    unfold rare
    rcases (show q=7 ∨ q=8 ∨ q=9 by omega) with rfl|rfl|rfl
    all_goals rcases (show z=1 ∨ z=2 by omega) with rfl|rfl
    all_goals first | omega | (rcases (show p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
  · obtain ⟨rfl,h1,h2,l1,l2,l3⟩ := narrow4 s d
    simp [fine,margin,edgeLine] at d
    rcases (show q=8 ∨ q=9 by omega) with rfl|rfl
    all_goals rcases (show z=1 ∨ z=2 ∨ z=3 by omega) with rfl|rfl|rfl
    all_goals first | omega | (rcases (show p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
  obtain ⟨rfl,h1,h2,rfl,l3⟩ := narrow5 s d
  simp [fine,margin,edgeLine] at d
  rcases (show z=1 ∨ z=2 ∨ z=3 by omega) with rfl|rfl|rfl <;> omega
end E612.Piers
