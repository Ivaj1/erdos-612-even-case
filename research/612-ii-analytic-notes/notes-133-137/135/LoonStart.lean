import LoonFunds
namespace E612.Loon
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}


def offset (r x L c : Int) := height r x L-c*(r-1)-max 0 (5050*(r-1)-1000*(x-L))

theorem floor26 (s : Gate r L x y z R p q w) (n : p+q+w≤21) (l : L≤x)
    (a0 : 26≤r) (b0 : r≤30) :
    0≤11*(3*r-1)*offset r x L 13080 + 1500*grant r x L - 220000*(x-L) := by
  obtain ⟨S,X,Y,_⟩:=size s n
  have b:=s.hl
  have t : 0≤33*offset r x L 13080 + 1500*(22*reach r x L) ∧
      0≤11*77*offset r x L 13080+1500*(22*24*reach r x L)-220000*(x-L) ∧
      0≤33*offset r x L 13080 +1500*(22*reach r x L-(3*r-40)+11*max 0 (edge r x L)) ∧
      0≤11*77*offset r x L 13080+1500*(22*23*reach r x L-13*(3*r-40)+11*23*max 0 (edge r x L))-220000*(x-L) := by
    unfold offset height ridge coat reach edge
    rcases Y with Y|Y <;> omega
  have g:=Int.mul_nonneg (show 0≤r-26 by omega) t.1
  have h:=Int.mul_nonneg (show 0≤r-26 by omega) t.2.2.1
  have i:=t.2.1;have j:=t.2.2.2
  have d : 0≤11*(3*r-1)*offset r x L 13080 + 1500*limb r x L - 220000*(x-L) := by
    unfold limb;grind
  have e : 0≤11*(3*r-1)*offset r x L 13080 + 1500*arm r x L - 220000*(x-L) := by
    unfold arm lower;grind
  unfold grant;omega

theorem floor31 (s : Gate r L x y z R p q w) (n : p+q+w≤21) (l : L≤x)
    (a0 : 31≤r) (b0 : r≤39) :
    0≤11*(3*r-1)*offset r x L 13250 + 1500*grant r x L - 220000*(x-L) := by
  obtain ⟨S,X,Y,_⟩:=size s n
  have b:=s.hl
  have t : 0≤33*offset r x L 13250 + 1500*(22*reach r x L) ∧
      0≤11*92*offset r x L 13250+1500*(22*29*reach r x L)-220000*(x-L) ∧
      0≤33*offset r x L 13250 +1500*(22*reach r x L-(3*r-40)+11*max 0 (edge r x L)) ∧
      0≤11*92*offset r x L 13250+1500*(22*28*reach r x L-18*(3*r-40)+11*28*max 0 (edge r x L))-220000*(x-L) := by
    unfold offset height ridge coat reach edge
    rcases Y with Y|Y <;> omega
  have g:=Int.mul_nonneg (show 0≤r-31 by omega) t.1
  have h:=Int.mul_nonneg (show 0≤r-31 by omega) t.2.2.1
  have i:=t.2.1;have j:=t.2.2.2
  have d : 0≤11*(3*r-1)*offset r x L 13250 + 1500*limb r x L - 220000*(x-L) := by
    unfold limb;grind
  have e : 0≤11*(3*r-1)*offset r x L 13250 + 1500*arm r x L - 220000*(x-L) := by
    unfold arm lower;grind
  unfold grant;omega
end E612.Loon
