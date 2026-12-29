import ThreeTools
namespace E612.Octet
set_option maxHeartbeats 28000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def lit (r x y : Int) : Prop := 2*(x+y)<24*r-8
def cost (r p q w : Int) := r*(p+q+w-24)+8-q
structure Step (r L x y z R p q w : Int) : Prop where
  hr : 1000≤r
  hL : 1≤L
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hR : 1≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  triple : x+y+z=24*r-8+q
  left : L+q=z+p
  right : R+q=x+w
  first : q*x+p*y≤2*r*p*q
  last : q*z+w*y≤2*r*q*w
  start : lit r x L
  finish : lit r R z

theorem flip (a : Step r L x y z R p q w) : Step r R z y x L w q p := by
  rcases a with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,aa,bb⟩
  unfold lit at aa bb
  constructor <;> try unfold lit
  all_goals grind


def reserve (r x y : Int) := (r:Rat)*(max 0 (12*r-24-x-y):Int)/11
end E612.Octet
