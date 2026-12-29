import SeaFace
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


theorem ten (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : wall r x L) : 10*(27-p-q-w)≤2*q-p-w := by
  by_cases v : 10*(27-p-q-w)≤2*q-p-w
  · exact v
  obtain ⟨_,_,a,b,u⟩:=upperClip s g
  have t:=s.left;have hr:=s.hr;have hp:=s.hp;have hw:=two s g j.1
  have d:=(lowTotal s (by omega)).1
  unfold wall at j
  have f : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|f
  · have :=u 1 1 11 3 (by decide) (by decide) (by omega) (by omega)
    omega
  · have :=u 1 1 9 6 (by decide) (by decide) (by omega) (by omega)
    omega
  · by_cases c : p≤3
    · have :=u 1 0 3 8 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 1 4 20 8 (by decide) (by decide) (by omega) (by omega)
    by_cases h : p=4
    · omega
    have :=u 1 4 17 8 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases c : p≤3
    · have :=u 1 0 3 10 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 1 4 16 10 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 5 13 (by decide) (by decide) (by omega) (by omega);omega
  have :=(capR s g).1
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p+w≤4) (by omega : 0≤r)
  omega

theorem travel (s : Stage r A B C D p q w k N) (t : 0<k)
    (a : d*(27-p-q-w)≤2*q-p-w) : d*k≤(A-B)-(C-D) := by
  obtain ⟨i,j⟩:=ratio s
  have :=Lake.first s
  have :=Int.mul_le_mul_of_nonneg_right a s.debit
  apply Int.le_of_mul_le_mul_left _ (by omega : 0<27-p-q-w)
  grind

theorem baseTen {o : Nat} (s : Descent r A B C D k N o) (j : wall r A B) :
    wall r C D ∧ 10*k≤(A-B)-(C-D) := by
  induction s with
  | stop a => exact ⟨j,by omega⟩
  | @move A B X Y C D p q w k N I J o s t ih =>
    have hh:=ih (propagate s j).1
    have b:=Lake.first s
    by_cases h : k=0
    · have :=Lake.order s;exact ⟨hh.1,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    have :=travel s (by omega) (ten u.toStep (by omega) s.start j)
    exact ⟨hh.1,by omega⟩
end E612.Sea
