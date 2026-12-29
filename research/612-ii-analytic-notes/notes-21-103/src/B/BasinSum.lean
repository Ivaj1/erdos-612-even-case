import BasinBreak
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


def paid (r x L : Int) := max 0 (x+L-12*r-1)
def line13 (r x L : Int) := 7*ceilPrice r x-5280*paid r x L

theorem flag13 (s : Step r L x y z R p q w) (g : 27≤p+q+w)
    (e : 13*(q-p)+37*(p+q+w-27)<2*(q-w)) :
    12*(paid r x L-paid r R z)≥7*(2*(q-w)-13*(q-p)-37*(p+q+w-27)) ∧ R≤x := by
  have hr:=s.hr;have i:=s.first;have t:=s.triple;have a:=s.left;have b:=s.right
  unfold paid
  rcases choices s g e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals have :=flat s (by omega);omega

theorem good13 (s : Step r L x y z R p q w) (a : L≤x) (g : 27≤p+q+w)
    (e : 2*(q-w)≤13*(q-p)+37*(p+q+w-27)) :
    7*(ceilPrice r x-ceilPrice r R)-5280*(paid r x L-paid r R z)≤
      7*440*(13*(z-L)+37*(p+q+w-27)) := by
  have u:=horizontal s a;have i:=s.right;have j:=s.left
  have f : paid r R z-paid r x L≤max 0 ((q-p)-(q-w)) := by
    unfold paid;omega
  by_cases b : R≤x
  · have := (sl s.hr b).2;omega
  have := (sl s.hr (by omega : x≤R)).1
  have :=coarse s
  omega

theorem follow13 (s : Step r L x y z R p q w) (a : L≤x) (g : 27≤p+q+w) :
    line13 r x L-line13 r R z≤7*440*(13*(z-L)+37*(p+q+w-27)) := by
  unfold line13
  by_cases d : 2*(q-w)≤13*(q-p)+37*(p+q+w-27)
  · have :=good13 s a g d;omega
  obtain ⟨t,c⟩ :=flag13 s g (by omega)
  have :=(sl s.hr c).2;have :=s.left;have :=s.right;omega

theorem sameLow (h : 2*x≤15*r) (hr : 16≤r) :
    line13 r x L≤7*income r x ∧ angle r x L≤91*income r x ∧ inc r x L=income r x := by
  unfold line13 paid angle debt inc boost income ceilPrice;omega

def base (r x L : Int) := max (91*inc r x L) (max (angle r x L) (13*line13 r x L))
def fund (r x L : Int) := base r x L+40040*(13*L+87*r)

theorem one (s : Step r L x y z R p q w) (a : L≤x) :
    fund r x L-fund r R z≤40040*37*(p+q+w-27) := by
  have i:=lift s
  unfold fund base
  by_cases b : p+q+w≤26
  · have :=sameLow (L:=L) (size s b).2.2.1 s.hr;omega
  have :=follow s a (by omega)
  have :=follow13 s a (by omega)
  omega

theorem path (t : Road r Bank.upper A B C D M N) :
    fund r A B-fund r C D≤40040*37*M := by
  induction t with
  | stop => omega
  | move a s _ ih => have := one s.toStep a;omega
end E612.Basin
