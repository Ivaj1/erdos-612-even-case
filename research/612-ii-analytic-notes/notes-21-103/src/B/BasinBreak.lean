import BasinLift
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


def ceilPrice (r x : Int) := -8360*x+8360*max 0 (x-4*r)+440*max 0 (2*x-11*r)
def cutPoint (r : Int) := min (420*r+112) (414*r+613)
def debt (r x L : Int) := max 0 (28*(x+5*L)-cutPoint r)

theorem sl (hr : 16≤r) (g : R≤x) :
    -8360*(x-R)≤ceilPrice r x-ceilPrice r R ∧ ceilPrice r x-ceilPrice r R≤880*(x-R) := by
  unfold ceilPrice;omega

theorem flag (s : Step r L x y z R p q w) (g : 27≤p+q+w)
    (e : 13*(q-p)+37*(p+q+w-27)<2*(q-w)) :
    1320*(debt r x L-debt r R z)≥91*440*(2*(q-w)-13*(q-p)-37*(p+q+w-27)) ∧ R≤x := by
  have hr:=s.hr;have i:=s.first;have t:=s.triple;have a:=s.left;have b:=s.right
  have hx:=s.hx;have hl:=s.hL;have st:=s.start
  unfold sector at st
  unfold debt cutPoint
  rcases choices s g e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals omega

theorem good (s : Step r L x y z R p q w) (a : L≤x) (g : 27≤p+q+w)
    (e : 2*(q-w)≤13*(q-p)+37*(p+q+w-27)) :
    91*(ceilPrice r x-ceilPrice r R)-1320*(debt r x L-debt r R z)≤
      91*440*(13*(z-L)+37*(p+q+w-27)) := by
  have u:=horizontal s a;have i:=s.right;have j:=s.left
  have f : debt r R z-debt r x L≤max 0 (28*(5*(q-p)-(q-w))) := by
    unfold debt;omega
  by_cases b : R≤x
  · have := (sl s.hr b).2;omega
  have := (sl s.hr (by omega : x≤R)).1
  have :=coarse s
  omega

def angle (r x L : Int) := 91*ceilPrice r x-1320*debt r x L
theorem follow (s : Step r L x y z R p q w) (a : L≤x) (g : 27≤p+q+w) :
    angle r x L-angle r R z≤91*440*(13*(z-L)+37*(p+q+w-27)) := by
  unfold angle
  by_cases d : 2*(q-w)≤13*(q-p)+37*(p+q+w-27)
  · have :=good s a g d;omega
  obtain ⟨t,c⟩ :=flag s g (by omega)
  have :=(sl s.hr c).2;have :=s.left;have :=s.right;omega
end E612.Basin
