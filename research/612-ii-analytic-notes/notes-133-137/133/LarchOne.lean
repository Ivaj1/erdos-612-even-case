import LarchGate
namespace E612.Larch
set_option maxHeartbeats 21000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}

def rank (q n : Int) :=
  7≤q ∧ (q=7→106≤n) ∧ (q=8→46≤n) ∧ (q=9→35≤n) ∧ (q=10→31≤n) ∧
    (q=11→29≤n) ∧ (q=12→28≤n) ∧ (q=13→28≤n)

structure Gate (r L x y z R p q w : Int) : Prop where
  hr : 300≤r
  hp : 1≤p
  hw : 1≤w
  hl : 1≤L
  hx : 1≤x
  hz : 1≤z
  he : 1≤R
  lo : L=z+p-q
  hi : R=x+w-q
  t : x+y+z=27*r-9+q
  e : q*x+p*y≤2*r*p*q
  f : q*z+w*y≤2*r*w*q
  start : mark r x L
  last : mark r R z
  levels : rank q (p+q+w)

theorem one (h : 300≤r) (b : 1≤L) (i : 1≤w) (j : 1≤p)
    (t : x+y+z=27*r-9+q) (a : q*x+p*y≤2*r*p*q)
    (l : L+q=z+p) (u : p+q+w=28) (c : 12≤q) (k : 2*x+L≤27*r-9) :
    x+52≤13*r+13*L := by
  apply Classical.byContradiction;intro v
  have : 13*r-52≤x := by omega
  have e : (q-p)*x≤p*((2*q-27)*r+9-p+L) := by
    have :=congrArg (fun u => p*u) l;have :=congrArg (fun u => p*u) t;grind
  have k : (2*q-27)*x≤(27-q)*((2*q-27)*r+q-18+L) := by
    have :=Int.mul_nonneg (show 0≤2*q-24 by omega) (show 0≤r by omega)
    have :=Int.mul_nonneg (show 0≤27-q-p by omega)
      (show 0≤x+(2*q-27)*r+9-(27-q)-p+L by grind)
    grind
  rcases (show q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25 ∨ q=26 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
theorem calm (a : Gate r L x y z R p q w) (e : p+q+w=28) :
    angle r R z ≤ angle r x L := by
  have h : 12≤q := by have h:=a.levels;unfold rank at h;omega
  have :=a.hr;have :=a.hw;have :=a.hp;have :=a.lo;have :=a.hi
  by_cases d : q≥13 ∨ p≤q
  · unfold angle;omega
  have t:=a.t;have g:=a.e
  have cut : (p=15 ∧ q=12 ∧ w=1) ∨ (p=14 ∧ q=12 ∧ w=2) ∨ (p=13 ∧ q=12 ∧ w=3) := by omega
  have :=a.hl;have :=a.hx;have :=a.he;have :=a.hz
  rcases cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold angle <;> omega

theorem rate (a : Gate r L x y z R p q w) (e : p+q+w=28) :
    24*(min (14*r+13) (x+14*L)- min (14*r+13) (R+14*z))+
    67*(max 0 (L-r)-max 0 (z-r))≤201*(w-1) := by
  have h : 12≤q := by have h:=a.levels;unfold rank at h;omega
  have :=a.hr;have :=a.hw;have :=a.hp;have :=a.lo;have :=a.hi
  have :=a.hl;have :=a.hz;have :=a.he
  by_cases d : 14≤q ∨ 16≤q+w
  · have z1 : L≤z := by omega
    have z2 : 24*(x+14*L-R-14*z)≤201*(w-1) := by omega
    omega
  have t:=a.t;have g:=a.e;have j:=a.f;have b:=a.last.1
  have cut : (p=15 ∧ q=12 ∧ w=1) ∨ (p=14 ∧ q=12 ∧ w=2) ∨ (p=13 ∧ q=12 ∧ w=3) ∨
       (p=14 ∧ q=13 ∧ w=1) ∨ (p=13 ∧ q=13 ∧ w=2) := by omega
  rcases cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem firstStep (a : Gate r L x y z R p q w) (e : p+q+w=28) :
    pocket r x L ≤ pocket r R z ∧ linear r x L≤ linear r R z+1675 := by
  constructor
  · have :=calm a e;unfold pocket;omega
  have k : 12≤q := by have h:=a.levels;unfold rank at h;omega
  have :=a.lo;have :=a.hi
  have v := one a.hr a.hl a.hw a.hp a.t a.e (by omega) e k a.start.2.1
  have u : cap r x L = min (14*r+13) (x+14*L) := by unfold cap;omega
  have d : min (14*r+13) (R+14*z) ≤ cap r R z := by unfold cap;omega
  have f:=rate a e;unfold linear;omega
end E612.Larch
