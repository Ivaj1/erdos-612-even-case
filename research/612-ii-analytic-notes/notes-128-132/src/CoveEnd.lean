import CoveFlow
namespace E612.Cove
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}


theorem calm (s : Gate r L x y z R p q w) (n : p+q+w≤21) :
    ridge r x L=0 ∧ ridge r R z=0 ∧ 0<speed p q w ∧
    0≤8*speed p q w + 20*(p+q+w-21) ∧ drop p q w≤0 ∧
    1000*drop p q w - 20000*(p+q+w-21) ≤ 8000*speed p q w := by
  have a:=(size s n).1;have b:=(size s.rev (by omega)).1
  have h:=rawLevels s;unfold rank at h
  have :=s.hp;have :=s.hw;have :=s.hr
  unfold ridge speed drop;omega

theorem plain (s : Gate r L x y z R p q w) (n : p+q+w≤20) :
    coat r x L=0 ∧ coat r R z=0 ∧
    height r x L-height r R z=1000*drop p q w := by
  have a:=loss s n;have k:=calm s (by omega)
  have :=s.hi;have :=s.lo
  have b : coat r x L=0 ∧ coat r R z=0 := by
    unfold coat speed at *;omega
  unfold height drop;omega

theorem zero (s : Gate r L x y z R p q w) (n : p+q+w=21) :
    coat r x L=0 ∨ (drain p q w ≤ -1000*drop p q w ∧
      600*speed p q w≤ -1000*drop p q w) := by
  have a:=(size s (by omega)).2.2.2
  have h:=rawLevels s;unfold rank at h
  have :=s.hp;have :=s.hw
  by_cases b : q=11
  · have :=a b;left;unfold coat;omega
  right;unfold drain drop speed;omega

theorem bridge (s : Gate r L x y z R p q w) (n : p+q+w=21) :
    height r x L≤height r R z ∧
    (0<depth r R z →
      coat r x L ≤ 600*speed p q w-3*min (1000*speed p q w) (depth r R z)/5) := by
  have a:=zero s n;have k:=calm s (by omega);have b:=(ease s).1
  have :=s.hi;have :=s.lo
  constructor
  · have f : 0≤coat r R z := by unfold coat;omega
    unfold height drop at *;omega
  unfold depth coat speed at *;omega

end E612.Cove
