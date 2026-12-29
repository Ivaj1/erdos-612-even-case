import BankContact
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

def gate (r x L u : Int) :=
  if u=1 then x≤13*(r-4+L)
  else 2*((x+11)/12)≤r-3+L

def valid (r x L u : Int) :=
  Window r L x (27*r+5-x-(L+2-u)) (L+2-u) (x-13) (12+u) 14 1 ∧ L+2-u≤x-13

def legal (r x L u : Int) :=
  sector r x L ∧ 1≤L ∧ L+2-u≤x-13 ∧ gate r x L u ∧ 13*(L+2-u)≤x+r-5

theorem limits (s : valid r x L u) (f : u=0 ∨ u=1) : legal r x L u := by
  obtain ⟨s,e⟩:=s
  obtain ⟨j,fj⟩:=s.a
  have :=s.hL;have :=s.last
  refine ⟨s.start,s.hL,e,?_,by omega⟩
  rcases f with rfl|rfl <;> simp [gate] <;> omega

theorem grant (hr : 16≤r) (s : legal r x L u) (f : u=0 ∨ u=1) : valid r x L u := by
  unfold legal sector at s
  refine ⟨⟨?_,?_,?_,?_⟩,by omega⟩
  · rcases f with rfl|rfl <;> simp [gate] at s <;> constructor <;> try unfold sector
    all_goals omega
  · refine ⟨(x+11+u)/(12+u),?_⟩
    rcases f with rfl|rfl <;> simp [gate] at s <;> simp +arith only <;> omega
  · refine ⟨(27*r+5-x-(L+2-u)+13)/14,?_⟩
    unfold HalfCore.Contact
    rcases f with rfl|rfl <;> simp [gate] at s <;> simp +arith only <;> omega
  exact ⟨L+2-u,by omega⟩

theorem gateEarly (s : gate r x L 0) (a : 16≤r) (b : 1≤L) : gate r x L 1 := by
  simp [gate] at *;omega

theorem front (a : 16≤r) (b : 1≤L) (s : gate r x L u) (f : u=0 ∨ u=1) :
    gate r x L 1 := by
  rcases f with rfl|rfl
  · exact gateEarly s a b
  exact s

theorem gateMove (s : gate r x L u) (a : X≤x) (b : L≤Y) :
    gate r X Y u := by
  by_cases f : u=1 <;> simp [gate,f] at s ⊢ <;> omega
end E612.Coral
