import MoorShallow
import MoorDeep
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

def path (r b : Int) := if 4*b≤9*r then shallow r b else deep r b
def fee (r b x : Int) := sum Piece.head x 0 (path r b)
def mass (r b x : Int) := sum Piece.tail x 0 (path r b)
theorem plan (s : Shift r b) :
    Works r b 0 (path r b) ∧ Leaves r b 0 (40175000*r+full Piece.head 0 (path r b)) (path r b) := by
  unfold path;split
  · exact ⟨shallowWorks s (by omega),shallowLeaves s (by omega)⟩
  exact ⟨deepWorks s (by omega),deepLeaves s (by omega)⟩

theorem point (s : Shift r b) (h : 0≤x) (i : x<8500*r) :
    Standard r b x (fee r b (x+1)-fee r b x) (mass r b (x+1)-mass r b x) :=
  rate (plan s).1 h i

theorem peak (s : Shift r b) (i : 0≤x) (e : x≤8500*r) (t : Touch r b x h) :
    1000*h+fee r b x+mass r b x ≤40175000*r+fee r b (8500*r) := by
  have v:=margin (plan s).1 (plan s).2 i e
  unfold fee mass; rw [atRight (x:=8500*r) (plan s).1 (by omega)]
  unfold Space at v;unfold Touch at t;omega

theorem ceiling (s : Shift r b) (d : b=7*r) :
    37*mass r b (8500*r)≤102000000*r := by
  unfold mass
  rw [atRight (plan s).1 (by omega)]
  unfold path;have :=s.1
  split
  · omega
  exact deepMass s d

theorem origin (s : Shift r b) : mass r b 0=0 := atLeft (plan s).1 (by omega) Piece.tail

theorem units (s : Shift r b) (x : Int) :
    0≤fee r b (x+1)-fee r b x ∧ fee r b (x+1)-fee r b x≤3600 ∧
    0≤mass r b (x+1)-mass r b x ∧ mass r b (x+1)-mass r b x≤2685 := by
  by_cases a : x<0
  · unfold fee mass
    have e (v : Piece → Int) : sum v (x+1) 0 (path r b)=0 ∧ sum v x 0 (path r b)=0 :=
      ⟨atLeft (plan s).1 (by omega) v,atLeft (plan s).1 (by omega) v⟩
    have :=e Piece.head;have :=e Piece.tail;omega
  by_cases u : x<8500*r
  · exact (point s (by omega) u).range
  have e (v : Piece → Int) : sum v (x+1) 0 (path r b)=sum v x 0 (path r b) := by
    rw [atRight (plan s).1 (by omega),atRight (plan s).1 (by omega)]
  unfold fee mass;have :=e Piece.head;have :=e Piece.tail;omega

theorem limits (v : Shift r b) (a : d≤x) :
    0≤fee r b x-fee r b d ∧ fee r b x-fee r b d≤3600*(x-d) ∧
    0≤mass r b x-mass r b d ∧ mass r b x-mass r b d≤2685*(x-d) := by

  have := Cliff.cumulative (fee r b) (s:=1) (t:=3600) a (by intro i _ _;have :=units v i;omega)
  have := Cliff.cumulative (fee r b) (s:= -1) (t:=0) a (by intro i _ _;have :=units v i;omega)
  have := Cliff.cumulative (mass r b) (s:=1) (t:=2685) a (by intro i _ _;have :=units v i;omega)
  have := Cliff.cumulative (mass r b) (s:= -1) (t:=0) a (by intro i _ _;have :=units v i;omega)
  omega
end E612.Moor
