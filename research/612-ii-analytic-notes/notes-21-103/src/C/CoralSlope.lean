import CoralPrice
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

def left (P : Int → Int → Rat) (x z i : Int) :=
  P (x-13*(i+1)) z-P (x-13*i) z
def down (P : Int → Int → Rat) (x z i : Int) :=
  P x (z-2*i)-P x (z-2*(i+1))

theorem defect (s : guards k e) (f : Price (165*k+e) P) :
    let x:=1910*k+14*e-3
    let z:=159*k+e-3
    ∃ i : Int, 1≤i ∧ i<62*k+e ∧
      (3<64*(left P x z i-left P x z 0) ∨ 3<64*(down P x z i-down P x z 0)) := by
  obtain ⟨i,a,b,c⟩:=jump s f
  have v:=(bend s f).1
  refine ⟨i,a,b,?_⟩
  unfold chord at *
  dsimp only [left,down]
  grind

def separate (P : Int → Int → Rat) (x z n : Int) :=
  ∀ i : Int, 1≤i → i<n → left P x z i≤left P x z 0 ∧ down P x z i≤down P x z 0

theorem excluded (s : guards k e) (f : Price (165*k+e) P) :
    ¬separate P (1910*k+14*e-3) (159*k+e-3) (62*k+e) := by
  intro v
  obtain ⟨i,u,l,w⟩:=defect s f
  have :=v i u l
  grind

theorem ranges (hr : 13530≤r) (f : Price r P) :
    let k:=r/165
    let e:=r%165
    ¬separate P (1910*k+14*e-3) (159*k+e-3) (62*k+e) := by
  have i : r=165*(r/165)+r%165 := by omega
  rw [i] at f
  exact excluded (by unfold guards;omega) f

theorem inside (s : guards k e) (t : 0≤i) (v : i≤62*k+e) :
    let x:=1910*k+14*e-3
    let z:=159*k+e-3
    1≤z-2*i ∧ z≤x-13*i ∧ sector (165*k+e) (x-13*i) z ∧ sector (165*k+e) x (z-2*i) := by
  unfold guards at s
  dsimp only [sector]
  omega
end E612.Coral
