import LakeFuse
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

def gap (r x L R z m : Int) := 440*(13*(z-L)+37*m)-(income r x-income r R)
def strip (r x L : Int) := 64≤r ∧ 45*r+56≤4*x ∧ x≤13*r ∧ r-2≤L ∧
  x+7*L<21*r+35 ∧ 13*(r-1)<x+L

theorem limit (s : Window r L x y z R p q w) (a : strip r x L)
    (b : gap r x L R z (p+q+w-27)≤22000) :
    28≤p+q+w ∧ 45*r≤4*R ∧
    gap r x L R z (p+q+w-27)=88*(120*p+252*q+183*w-4995) := by
  unfold strip at a
  have v := s.left;have e:=s.right;have :=s.hp;have :=s.hw
  have g : 28≤p+q+w := by
    by_cases h : p+q+w≤27
    · have := Shore.capExact s h;have := lowTotal s.toStep h;omega
    omega
  have d : 45*r≤4*R := by
    by_cases h : R≤x
    · have := (gradient s.hr h).2.1
      unfold gap at b
      omega
    omega
  refine ⟨g,d,?_⟩
  have j : income r x-income r R= -176*(x-R) := by
    by_cases k : R≤x
    · exact (gradient s.hr k).2.2.2.2.2 d
    have := (gradient s.hr (by omega : x≤R)).2.2.2.2.2 (by omega)
    omega
  unfold gap;omega

theorem sizeMove (s : Step r L x y z R p q w) (a : 28≤p+q+w)
    (e : 120*p+252*q+183*w-4995≤250) :
    10≤q ∧ 0≤q-w ∧ q-w≤12 ∧ 0≤p-q ∧ p-q≤11 ∧
    (q=12 → p≤16) ∧ (q=11 → p≤19) := by
  have l := (low s).1;have h :=s.hp;have i :=s.hw
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ 14≤q by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|a
  · have := (low s).2.1 rfl;omega
  · have := (low s).2.2.1 rfl;omega
  · have := (low s).2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.2.2.2 rfl;omega
  omega

theorem charges (s : Step r L x y z R p q w) (a : 28≤p+q+w)
    (c : q≤12 → w≠1) (g : p=14 → q=12 → w≠2) :
    63≤120*p+252*q+183*w-4995 ∧
    (120*p+252*q+183*w-4995≤124 → p=16 ∧ q=11 ∧ w=2) := by
  have l := (low s).1;have h :=s.hp;have i :=s.hw
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ 14≤q by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|a
  · have := (low s).2.1 rfl;omega
  · have := (low s).2.2.1 rfl;omega
  · have := (low s).2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.2.2.2 rfl;omega
  omega

theorem firstMove (s : Window r L x y z R p q w) (a : strip r x L)
    (b : gap r x L R z (p+q+w-27)≤22000) :
    x-12≤R ∧ R≤x ∧ L-11≤z ∧ z≤L ∧ 5544≤gap r x L R z (p+q+w-27) ∧
    (gap r x L R z (p+q+w-27)≤10912 → R=x-9 ∧ z=L-5 ∧ 16*(5*r+7)≤5*x+16*L) := by
  obtain ⟨v,t,g⟩ := limit s a b
  have f := sizeMove s.toStep v (by omega)
  have := s.left;have := s.right;have := s.triple
  unfold strip at a
  have c : q≤12 → w≠1 := by
    intro e j
    subst w
    have u:=s.last
    rcases (show q=10 ∨ q=11 ∨ q=12 by omega) with rfl|rfl|rfl <;> omega
  have d : p=14 → q=12 → w≠2 := by
    rintro rfl rfl rfl
    have :=s.first;omega
  have m := charges s.toStep v c d
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro l
  obtain ⟨rfl,rfl,rfl⟩ := m.2 (by omega)
  have :=s.first;omega
end E612.Lake
