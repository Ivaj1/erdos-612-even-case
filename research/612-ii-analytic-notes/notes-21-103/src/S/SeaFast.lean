import SeaTen
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def ceiling (r : Int) := max (81*r-245)
  (13*(6*(5*r-7)/7)+12*(3*(5*r-7)/7-10))

theorem fast (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : wall r x L) (v : 2*q-p-w<19*(27-p-q-w)) :
    13*x+12*L≤ceiling r := by
  obtain ⟨_,_,a,b,u⟩:=upperClip s g
  have t:=s.left;have hr:=s.hr;have hp:=s.hp;have hw:=two s g j.1
  have d:=(lowTotal s (by omega)).1
  unfold wall at j
  unfold ceiling
  have f : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|f
  · have :=u 13 12 154 2 (by decide) (by decide) (by omega) (by omega)
    omega
  · have :=u 13 12 128 5 (by decide) (by decide) (by omega) (by omega)
    omega
  · by_cases c : p≤5
    · have :=u 13 12 113 7 (by decide) (by decide) (by omega) (by omega);omega
    by_cases h : p=7
    · have :=u 1 4 15 7 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 1 0 6 7 (by decide) (by decide) (by omega) (by omega)
    have :=u 0 1 3 7 (by decide) (by decide) (by omega) (by omega)
    have : x≤6*(5*r-7)/7 := (Int.le_ediv_iff_mul_le (by decide : (0:Int)<7)).2 (by omega)
    have : z≤3*(5*r-7)/7 := (Int.le_ediv_iff_mul_le (by decide : (0:Int)<7)).2 (by omega)
    omega
  · have :=u 13 12 102 9 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 13 12 89 11 (by decide) (by decide) (by omega) (by omega);omega
  have :=capR s g
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p+w≤6) (by omega : 0≤r)
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p≤4) (by omega : 0≤r)
  omega

theorem slow (s : Step r L x y z R p q w) (g : p+q+w≤26) (j : fence r x L)
    (v : 19*(27-p-q-w)≤2*q-p-w) : 16*(27-p-q-w)≤4*(q-p)-(q-w) := by
  have :=s.hp;have :=two s g j.1.1;have :=(lowTotal s (by omega)).1
  by_cases h : p=9 ∧ q=15 ∧ w=2
  · obtain ⟨rfl,rfl,rfl⟩:=h
    have :=s.last;have :=s.triple;have :=s.left;have :=j.2;omega
  omega

theorem drift (s : Stage r A B C D p q w k N) (t : 0<k) (j : fence r A B)
    (v : 19*(27-p-q-w)≤2*q-p-w) : 16*k≤C+4*D-(A+4*B) := by
  obtain ⟨y,z,R,u,_⟩:=s.step
  have :=Lake.first s
  have :=Int.mul_le_mul_of_nonneg_left (slow u.toStep (by omega) j v) s.debit
  have :=(limit4 s j.1.1 j.1.2.1).2
  apply Int.le_of_mul_le_mul_left _ (by omega : 0<27-p-q-w)
  grind
end E612.Sea
