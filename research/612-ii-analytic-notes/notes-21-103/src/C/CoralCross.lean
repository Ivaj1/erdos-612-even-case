import CoralSharp
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

def triple (r L x y z p q : Int) :=
  (∃ i, HalfCore.Contact r L x y 1 p q i) ∧
  (∃ i, HalfCore.Contact r x y z p q 1 i) ∧ near r z y 1 q

theorem singleEdge (s : near r L A 1 u) :
    (∃ i, HalfCore.Contact r A L x u 1 p i) ↔ x≤(2*r-L)*p := by
  obtain ⟨i,f,g,h,j⟩:=s
  unfold HalfCore.Contact
  have t : i=L := by omega
  subst i
  constructor
  · rintro ⟨i,d,c,l,w⟩
    rw [show i=L by omega] at w
    omega
  exact fun v => ⟨L,by omega⟩

theorem clear (s : Window r L x y z R p q 1) (v : x≤(2*r-L)*p) :
    triple r L x y z p q := by
  refine ⟨?_,s.b,s.c⟩
  obtain ⟨i,f,g,h,j⟩:=s.a
  have e : i≤2*r-L := by
    by_cases c : 2*r-L<i
    · have :=Int.mul_le_mul_of_nonneg_right (show 2*r-L≤i-1 by omega) (show 0≤p by have:=s.hp;omega)
      omega
    omega
  exact ⟨i,by unfold HalfCore.Contact;omega⟩

theorem cap (s : Window r L x y z R p q 1) (t : regular p q 1) (v : z≤R) :
    (x≤(2*r-L)*p ↔ x+13*L≤26*r) ∧ (x+13*L≤26*r → R+13*z≤26*r) := by
  have h:=s.start;unfold sector at h
  have a:=s.last; have b:=s.left;have c:=s.right;have d:=s.triple
  rcases t with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · omega
  · obtain ⟨i,f⟩:=s.a;omega
  omega

theorem seam (s : Window r L x y z R p q 1) (t : regular p q 1) (v : z≤R)
    (j : near r L A 1 u) :
    (∃ i, HalfCore.Contact r A L x u 1 p i) ↔ x+13*L≤26*r :=
  (singleEdge j).trans (cap s t v).1

theorem reinforce (s : Window r L x y z R p q 1) (t : regular p q 1)
    (v : z≤R) (e : x+13*L≤26*r) : triple r L x y z p q ∧ R+13*z≤26*r :=
  ⟨clear s ((cap s t v).1.mpr e),(cap s t v).2 e⟩
end E612.Coral
