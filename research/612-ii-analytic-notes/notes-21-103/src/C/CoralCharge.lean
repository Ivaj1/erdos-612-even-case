import CoralRare
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem drops (r x L R z : Int) :
    V1 r x L-V1 r R z≤15625*max 0 (X1 x L-X1 R z) ∧
    V2 r x L-V2 r R z≤15625*max 0 (X2 x L-X2 R z) ∧
    V3 r x L-V3 r R z≤15625*max 0 (X3 x L-X3 R z) := by
  have :=drop1 (f1 r) (X1 x L) (X1 R z)
  have :=drop2 (f2 r) (f1 r) (X2 x L) (X2 R z)
  have :=drop3 (f3 r) (f2 r) (f1 r) (X3 x L) (X3 R z)
  unfold V1 V2 V3;omega

theorem basic (s : Step r L x y z R p q w) (a : 28≤p+q+w) (d : ¬hard p q w) :
    shell r x L-shell r R z≤2343750*(p+q+w-27) := by
  have :=s.hw;have :=s.left;have :=s.right;have :=low s
  have ⟨d1,d2,d3⟩:=drops r x L R z
  unfold X1 at d1;unfold X2 at d2;unfold X3 at d3
  unfold hard at d
  have bound : 2*(q-w)-5*(q-p)≤25*(p+q+w-27) ∧
      2*(q-w)-7*(q-p)≤25*(p+q+w-27) := by
    have :=s.hp;omega
  unfold shell base;omega

theorem beyond1 (hr : 16≤r) (h : 17*r≤2*R+5*z) :
    V1 r x L-V1 r R z≤8125*max 0 (X1 x L-X1 R z) := by
  have :=outer1 (c:=f1 r) (Y:=X1 R z) (X1 x L) (by unfold X1 f1;omega)
  unfold V1;omega
theorem beyond2 (hr : 16≤r) (h : 17*r≤2*R+7*z) :
    V2 r x L-V2 r R z≤8125*max 0 (X2 x L-X2 R z) := by
  have :=outer2 (b:=f2 r) (c:=f1 r) (Y:=X2 R z) (X2 x L)
    (by unfold X2 f2;omega) (by unfold X2 f2 f1;omega)
  unfold V2;omega
theorem beyond3 (hr : 16≤r) (h : 19*r+12≤2*R+13*z) :
    V3 r x L-V3 r R z≤8125*max 0 (X3 x L-X3 R z) := by
  have :=outer3 (a:=f3 r) (b:=f2 r) (c:=f1 r) (Y:=X3 R z) (X3 x L)
    (by unfold X3 f3;omega) (by unfold X3 f2 f3;omega) (by unfold X3 f3 f1;omega)
    (by unfold X3 f3 f2 f1;omega)
  unfold V3;omega

theorem tough (s : Step r L x y z R p q w) (a : 28≤p+q+w) (d : hard p q w) :
    shell r x L-shell r R z≤2343750*(p+q+w-27) := by
  have :=s.hw;have :=s.left;have :=s.right;have :=s.hL
  obtain ⟨b3,b2,b1⟩:=rarePlace s a d
  obtain ⟨n2,n1,n3⟩:=rareSize s a
  have c2:=beyond2 (x:=x) (L:=L) s.hr b2
  have c3:=beyond3 (x:=x) (L:=L) s.hr b3
  unfold X2 at c2;unfold X3 at c3
  have c0 : base x L-base R z≤2343750*(p+q+w-27) := by unfold base;omega
  rcases b1 with b1|b1
  · have c1:=beyond1 (x:=x) (L:=L) s.hr b1
    unfold X1 at c1
    rcases n3 with n3|n3
    · unfold shell;omega
    have :=inactive (r:=r) (x:=x) (L:=L) (by omega);unfold shell;omega
  rw [face3 (by omega) b1]
  rcases n3 with n3|n3
  · unfold shell;omega
  omega

theorem gain (s : Step r L x y z R p q w) (a : 27≤p+q+w) :
    shell r x L-shell r R z≤2343750*(p+q+w-27) := by
  by_cases u : p+q+w≤27
  · have :=quiet s u;omega
  by_cases d : hard p q w
  · exact tough s (by omega) d
  exact basic s (by omega) d
end E612.Coral
