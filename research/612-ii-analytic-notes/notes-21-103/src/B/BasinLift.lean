import BasinContact
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


def boost (r x L : Int) := max 0 (min (154*(4*x-45*r)) (55*bar r x L))
def inc (r x L : Int) := income r x+boost r x L

theorem slope (s : Step r L x y z R p q w) (a : 45*r≤4*x) (b : 45*r≤4*R)
    (h : 0<bar r x L) (g : 27≤p+q+w) :
    income r x+55*bar r x L-(income r R+55*bar r R z)≤440*(13*(z-L)+37*(p+q+w-27)) := by
  have t:=tollRate s h g
  have v:income r x-income r R= -176*(x-R) := by
    by_cases c : R≤x
    · exact (gradient s.hr c).2.2.2.2.2 b
    have :=(gradient s.hr (by omega : x≤R)).2.2.2.2.2 a
    omega
  have :=s.left;have :=s.right
  unfold bar;omega

theorem lift (s : Step r L x y z R p q w) :
    inc r x L-inc r R z≤440*(13*(z-L)+37*(p+q+w-27)) := by
  have w0:=wing s
  unfold inc boost
  by_cases a : 45*r<4*x ∧ 0<bar r x L
  · have g : 27≤p+q+w := by
      by_cases c : p+q+w≤26
      · have :=(size s c).2.2.1;have :=s.hr;omega
      omega
    have t:=topPrice s a.2 g
    unfold flatTop at t
    by_cases b : 45*r≤4*R
    · have :=slope s (by omega) b a.2 g;omega
    omega
  omega

theorem liftRoad {P : Region} (t : Road r P A B C D M N) :
    inc r A B-inc r C D≤440*(13*(D-B)+37*M) := by
  induction t with
  | stop => omega
  | move _ s _ ih => have := lift s.toStep;omega

theorem stronger (hr : 16≤r) (g : 15*r≥2*C) (t : Road r Bank.upper A B C D M N) :
    boost r A B≤gap r A B C D M := by
  have :=liftRoad t
  unfold inc boost at this;unfold gap boost;omega

theorem exampleGone (s : Case 80 995 99 465 112 262 257 h 15 1637 268 251 5 16 5)
    (t : Road 80 Bank.upper 995 99 465 112 h N) : False := by
  have e:=stronger (by decide : (16:Int)≤80) (by decide : (15:Int)*80≥2*465) t
  have b:=s.miss
  have f : Reef.tag 80 995 99=7 := by decide +kernel
  unfold Bank.share at b
  rw [f] at b
  unfold gap income boost bar at e;omega
end E612.Basin
