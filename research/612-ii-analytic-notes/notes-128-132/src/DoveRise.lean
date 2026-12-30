import DoveCredit
namespace E612.Dove
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r t p q w x y z b u g i n k R H P W D A L E F M V J C B a s d j m v l o : Int}
variable {e g' P' Q' W' X Y Z C' α β τ d' v' k' j' : Rat}

theorem one (h : 360≤r) (b : 1≤L) (i : 1≤w) (j : 1≤p)
    (t : x+y+z=27*r-9+q) (a : q*x+p*y≤2*r*p*q)
    (l : L+q=z+p) (u : p+q+w=28) (c : 12≤q) (k : 2*x+L≤27*r-9) :
    x+24≤13*r+13*L := by
  apply Classical.byContradiction;intro v
  have : 13*r-24≤x := by omega
  have e : (q-p)*x≤p*((2*q-27)*r+9-p+L) := by
    have :=congrArg (fun u => p*u) l;have :=congrArg (fun u => p*u) t;grind
  have k : (2*q-27)*x≤(27-q)*((2*q-27)*r+q-18+L) := by
    have :=Int.mul_nonneg (show 0≤2*q-24 by omega) (show 0≤r by omega)
    have :=Int.mul_nonneg (show 0≤27-q-p by omega)
      (show 0≤x+(2*q-27)*r+9-(27-q)-p+L by grind)
    grind
  rcases (show q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25 ∨ q=26 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
def level (r x L : Int) := min (14*r) (max (x+14*L) (2*x+L-13*r+24))

theorem tollPaid (hw : 1≤w) (j : 28≤p+q+w)
    (b : x+24≤13*r+13*L ∨ 29≤p+q+w)
    (l : L=z+p-q) (t : R=x+w-q)
    (e : 24*min (14*r+44) (x+14*L) ≤ 24*min (14*r+44) (R+14*z)+67*(2*R+z+25*(p+q+w-27)-2*x-L)) :
    24*level r x L ≤24*level r R z+67*(2*R+z+25*(p+q+w-27)-2*x-L) := by
  unfold level;omega

theorem gain (v : 24*level r x L ≤24*level r R z+67*(2*R+z+25*(p+q+w-27)-2*x-L))
    (j : 28≤p+q+w) (hw : 1≤w) (d : 1≤R) (l : L=z+p-q) (t : R=x+w-q)
    (e : r<L → 67*(24*(p+q+w-28)+3*(w-1))<336*(p-q) →
        14*r≤R+14*z ∧ L-z≤24*(p+q+w-28)+3*(w-1)) :
    core r x L≤core r R z+1675*(p+q+w-27) := by
  unfold level at v
  by_cases a : L≤r
  · unfold core;omega
  by_cases f : 336*(p-q)≤67*(24*(p+q+w-28)+3*(w-1))
  · clear v;unfold core;omega
  have :=e (by omega) (by omega)
  unfold core;omega
end E612.Dove
