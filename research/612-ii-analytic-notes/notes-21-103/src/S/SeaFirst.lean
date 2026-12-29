import SeaMid
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def stock15 (r A B : Int) := max 0 (2*(3*r+A)-13*B+14)
def front (r A B : Int) := 104*(A+4*B)-5*stock15 r A B

theorem surface83 (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : wide r x L) (v : 2*q-p-w<19*(27-p-q-w)) :
    13*x+12*L≤83*r-223 := by
  obtain ⟨_,_,a,b,u⟩:=upperClip s g
  have t:=s.left;have hr:=s.hr;have hp:=s.hp;have hw:=two s g j.1
  have d:=(lowTotal s (by omega)).1
  have f : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|f
  · have :=u 13 12 154 2 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 13 12 128 5 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 13 12 115 7 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 13 12 102 9 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 13 12 89 11 (by decide) (by decide) (by omega) (by omega);omega
  have :=capR s g
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p+w≤6) (by omega : 0≤r)
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p≤4) (by omega : 0≤r)
  omega

theorem advance (s : Stage r A B C D p q w k N) (t : 0<k) (j : wide r A B)
    (v : 19*(27-p-q-w)≤2*q-p-w) : 1664*k≤front r C D-front r A B := by
  obtain ⟨y,z,R,u,_⟩:=s.step
  have :=Lake.first s
  have :=Lake.order s
  have :=two u.toStep (by omega) j.1
  unfold front stock15
  by_cases h : p=9 ∧ q=15 ∧ w=2
  · obtain ⟨rfl,rfl,rfl⟩:=h
    have :=(limit4 s j.1 j.2.1).2
    have :=ratio s;have :=u.last;have :=u.triple;have :=u.left
    have kv : k=1 := by omega
    subst k
    omega
  have a : 16*(27-p-q-w)≤4*(q-p)-(q-w) := by omega
  have b : 16*k≤C+4*D-(A+4*B) := by
    have :=Int.mul_le_mul_of_nonneg_left a s.debit
    have :=(limit4 s j.1 j.2.1).2
    apply Int.le_of_mul_le_mul_left _ (by omega : 0<27-p-q-w)
    grind
  omega
end E612.Sea
