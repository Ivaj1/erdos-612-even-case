import LakeReport
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


def bar (r x L : Int) := 22*L-2*x+6*r-max 60 (216-5*r)

theorem clear (s : Step r L x y z R p q w) (h : 0<bar r x L) :
    (q=10 → p=20 → w≠1) ∧ (q=11 → p=17 → w≠1) ∧ (q=12 → p=15 → w≠1) := by
  have a:=s.last;have b:=s.triple;have c:=s.left;have e:=s.start;have g:=s.hL
  unfold sector at e
  unfold bar at h
  refine ⟨?_,?_,?_⟩
  all_goals rintro rfl rfl rfl;omega

theorem tollRate (s : Step r L x y z R p q w) (h : 0<bar r x L) (g : 27≤p+q+w) :
    0≤315*(q-p)+13*(q-w)+740*(p+q+w-27) := by
  have l := (low s).1;have h' :=s.hp;have i :=s.hw
  obtain ⟨a,b,c⟩:=clear s h
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ 14≤q by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|v
  · have := (low s).2.1 rfl;omega
  · have := (low s).2.2.1 rfl;omega
  · have := (low s).2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.1 rfl;by_cases j : w=1 <;> omega
  · have := (low s).2.2.2.2.2.1 rfl;by_cases j : w=1 <;> omega
  · have := (low s).2.2.2.2.2.2.1 rfl;by_cases j : w=1 <;> omega
  · have := (low s).2.2.2.2.2.2.2 rfl;omega
  omega

def flatTop (r x : Int) := income r x+154*max 0 (4*x-45*r)
theorem topPrice (s : Step r L x y z R p q w) (h : 0<bar r x L) (g : 27≤p+q+w) :
    flatTop r x-flatTop r R≤440*(13*(z-L)+37*(p+q+w-27)) := by
  have f:=wing s;have e:=s.left;have u:=s.right;have v:=s.hr
  unfold flatTop
  by_cases a : x≤R
  · omega
  have b : income r x+154*max 0 (4*x-45*r)-(income r R+154*max 0 (4*R-45*r))≤880*(x-R) ∧
        (21*r≤2*R → income r x+154*max 0 (4*x-45*r)-(income r R+154*max 0 (4*R-45*r))≤440*(x-R)) := by
    unfold income;omega
  by_cases d : 2*(q-w)≤13*(q-p)+37*(p+q+w-27)
  · omega
  have := clear s h
  rcases choices s g (by omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals first | omega | have := Lake.flat s (by omega);omega
end E612.Basin
