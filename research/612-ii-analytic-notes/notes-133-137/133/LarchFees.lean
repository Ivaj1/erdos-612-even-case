import LarchOne
namespace E612.Larch
set_option maxHeartbeats 21000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}

def slip (p q w : Int) := max 0 (max (q-w-14*(q-p)) (2*(q-w)-(q-p)))
def slide (p q w : Int) := max 0 (max (26*(12*(p-q)-(q-w))) (17*(11*(p-q)-3*(q-w))))
def money (p q w : Int) := 26*67*(24*(p+q+w-28)+3*(w-1))
def rough (p q w : Int) :=
  26*24*slip p q w+16*slide p q w+26*67*max 0 (p-q)

def rare (p q w : Int) := (p=19 ∧ q=10 ∧ w=2) ∨ (p=21 ∧ q=10 ∧ w=1) ∨ (p=19 ∧ q=11 ∧ w=1) ∨ (p=20 ∧ q=10 ∧ w=1) ∨
  (p=15 ∧ q=11 ∧ w=3) ∨
  (p=16 ∧ q=11 ∧ w=2) ∨
  (p=17 ∧ q=11 ∧ w=1) ∨
  (p=17 ∧ q=11 ∧ w=2) ∨
  (p=18 ∧ q=11 ∧ w=1) ∨
  (p=15 ∧ q=12 ∧ w=2) ∨
  (p=16 ∧ q=12 ∧ w=1)

theorem faces (a : Gate r L x y z R p q w) :
    cap r x L - cap r R z ≤ slip p q w ∧
    pocket r x L - pocket r R z ≤ slide p q w ∧
    max 0 (L-r)-max 0 (z-r)≤max 0 (p-q) := by
  have :=a.lo;have :=a.hi
  have d : angle r R z-angle r x L≤slide p q w := by unfold angle slide;omega
  refine ⟨?_,?_,by omega⟩
  · unfold cap slip;omega
  · have : 0≤slide p q w := by unfold slide;omega
    unfold pocket;omega

theorem major (h : 7≤q) (j : 1≤p) (l : 1≤w) :
    rough p q w ≤15470*max 0 (p-q)+1248*q+816*w := by
  have a : slip p q w ≤14*max 0 (p-q)+2*q := by unfold slip;omega
  have b : slide p q w ≤312*max 0 (p-q)+51*w := by unfold slide;omega
  unfold rough;omega

theorem costs (j : 1≤p) (l : 1≤w) (d : rank q (p+q+w)) (c : 29≤p+q+w) :
    rough p q w≤money p q w ∨ rare p q w := by
  have b:=major d.1 j l
  unfold rank at d
  by_cases a : p≤q ∨ q≤w ∨ 12*(p-q)≤q-w
  · left;unfold money
    by_cases t : 11≤q
    · omega
    rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 by omega) with rfl|rfl|rfl|rfl <;> omega
  have s : slip p q w=q-w+14*(p-q) := by unfold slip;omega
  have t : slide p q w=26*(12*(p-q)-(q-w)) := by unfold slide;omega
  have z : rough p q w = 15470*(p-q)+208*(q-w) := by unfold rough;omega
  by_cases v : 15470*(p-q)+208*(q-w)≤26*67*(24*(p+q+w-28)+3*(w-1))
  · left;unfold money;omega
  right
  have f : 10≤q ∧ q≤12 := by
    by_cases i : 13≤q
    · omega
    by_cases i : 10≤q
    · omega
    rcases (show q=7 ∨ q=8 ∨ q=9 by omega) with rfl|rfl|rfl <;> omega
  clear b s t z a
  rcases (show q=10 ∨ q=11 ∨ q=12 by omega) with rfl|rfl|rfl
  · unfold rare;simp;omega
  · unfold rare;simp;omega
  · unfold rare;simp;omega
end E612.Larch
