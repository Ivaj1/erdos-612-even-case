import LarchGate
namespace E612.Larch
set_option maxHeartbeats 21000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}

def bump (r x L : Int) := max 0 (min (228*(5*x-60*L-18*r+180))
    (min (1860*(x-6*L-6*r+18)) (589*(5*x-33*r-5))))
def phi (r x L : Int) := 2945*(2*x+13*L)+bump r x L
def cut (r x L : Int) := max 0 (x+L-12*r-1)
def pr (r x L n : Int) := 7*phi r x L-2945*n*cut r x L
def over (r x L : Int) := max 0 (min (2*x-13*r-r/5-2) (4*(x-6*L-6*r+18)))

theorem zone (v : 0<bump r x L) : 0<over r x L ∧ 5*x>33*r+5 ∧ 127*r-42≤20*(x-L) ∧
      11*phi r x L≤2945*(37*(x-L)-54*r+540) := by
  unfold phi bump over at *;omega

theorem ample (h : 300≤r) (b : 1≤z) (l : L=z+p-q) (t : R=x+w-q)
    (v : bump r R z < bump r x L) :
    bump r x L-bump r R z≤1140*(q-w+12*(q-p)) ∨
    bump r x L-bump r R z≤1860*(q-w+6*(q-p)) ∨
    bump r x L-bump r R z≤2945*(q-w) ∧ R≤9*r := by
  unfold bump at *;omega

theorem kept (h : 300≤r) (b : 1≤z) (l : L=z+14-13) (t : R=x+1-13)
    (a : 13*x+14*y≤2*r*14*13) (e : x+y+z=27*r-9+13) :
    bump r x L≤bump r R z := by unfold bump;omega

theorem reflection (hu : 1≤p) (hw : 1≤w) (n : 14≤q) (i : p+q+w≤26) (u : R=x+w-q) (v : L=z+p-q)
    (a : bump r x L=0) : bump r R z=0 := by
  unfold bump at *;omega

theorem vanish (h : 300≤r) (i : 20*(x-L)≤170*r) (j : 20*(R-z)≤170*r)
    (l : L=z+p-q) (t : R=x+w-q) (a : 1≤p) (c : 1≤q) (b : 1≤w)
    (u : p+q+w≤30) (f : 0<bump r x L ∨ 0<bump r R z) :
    cut r x L=0 ∧ cut r R z=0 := by unfold bump cut at *;omega
end E612.Larch
