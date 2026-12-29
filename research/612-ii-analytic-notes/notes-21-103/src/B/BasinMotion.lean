import BasinGate
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


theorem backMove (s : Step r L x y z R p q w) (a : L≤x) (i : q<w) :
   7*(mask r R z-mask r x L)+48*(paid r R z-paid r x L)≤
   28*(13*(q-p)+19*(q-w)+37*(p+q+w-27)) := by
  have v:=spread s
  have b : paid r R z-paid r x L≤max 0 (w-p) := by
    have :=s.left;have :=s.right;unfold paid;omega
  have :=horizontal s a;have :=s.hp;have :=(low s).1
  by_cases k : 10≤q
  · omega
  have :=(low s).2.1;have :=(low s).2.2.1;have :=(low s).2.2.2.1
  omega

theorem frontMove (s : Step r L x y z R p q w) (i : w≤q) (g : 27≤p+q+w)
    (u : mask r x L<mask r R z) :
   7*(mask r R z-mask r x L)+48*(paid r R z-paid r x L)≤
   28*(13*(q-p)-2*(q-w)+37*(p+q+w-27)) := by
  have v:=spread s
  have b : paid r R z-paid r x L≤max 0 (w-p) := by
    have :=s.left;have :=s.right;unfold paid;omega
  have e:=s.hp;have f:=s.hw
  by_cases j : 28≤p+q+w
  · by_cases c : 0≤q-p
    · omega
    by_cases h : q≤16
    · omega
    omega
  have k:=lowTotal s (by omega)
  by_cases l : q=14 ∧ w=1
  · have :=single s (by omega) (by omega) l.2;omega
  by_cases d : q=14 <;> omega

def pool (r x L : Int) := 13*line13 r x L+40040*(13*L+87*r)-10010*mask r x L

theorem payGain (s : Step r L x y z R p q w) (a : L≤x) (g : 27≤p+q+w) :
    pool r x L-pool r R z≤40040*37*(p+q+w-27) := by
  have i:=s.right;have j:=s.left
  unfold pool
  by_cases u : mask r R z≤mask r x L
  · have :=follow13 s a g;omega
  unfold line13
  by_cases d : w≤q
  · have :=frontMove s d g (by omega)
    have :=(sl s.hr (by omega : R≤x)).2;omega
  have :=backMove s a (by omega)
  have :=(sl s.hr (by omega : x≤R)).1;omega

theorem payLoss (s : Step r L x y z R p q w) (g : p+q+w≤26) :
    pool r x L-pool r R z≤40040*37*(p+q+w-27) := by
  have i:=s.right;have j:=s.left;have :=lowTotal s (by omega)
  have hr:=s.hr
  obtain ⟨v,u,d,_⟩:=size s g
  have a : line13 r x L=7*income r x ∧ line13 r R z=7*income r R := by
    unfold Bank.T at v u
    unfold line13 income paid ceilPrice;omega
  unfold pool
  by_cases h : 11*r<2*x
  · have :=maskLoss s g h;have :=(gradient hr (by omega : R≤x)).2.1;omega
  by_cases k : 5*r<x
  · have :=warmMask s g k;have :=(gradient hr (by omega : R≤x)).2.2.1 (by omega);omega
  have : mask r R z=0 ∧ mask r x L=0 := by unfold mask;omega
  have :=wing s;omega

theorem poolStep (s : Step r L x y z R p q w) (a : L≤x) :
    pool r x L-pool r R z≤40040*37*(p+q+w-27) := by
  by_cases g : p+q+w≤26
  · exact payLoss s g
  exact payGain s a (by omega)

theorem flow (t : Road r Bank.upper A B C D M N) :
    pool r A B-pool r C D≤40040*37*M := by
  induction t with
  | stop => omega
  | move a s _ ih => have := poolStep s.toStep a;omega
end E612.Basin
