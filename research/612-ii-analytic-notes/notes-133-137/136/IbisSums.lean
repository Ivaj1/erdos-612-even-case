import IbisCost
namespace E612.Ibis
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


def excess (r x L : Int) := 10*ht r x L-116679*r
def excess2 (r x L : Int) := 671*ht r x L+890*829*(x-L)-890*16830*r

theorem floor (s : Gate r L x y z R p q w) (i : p+q+w≤24) (l : L≤x) :
    132*(3*r-1)*excess r x L+133500*(roof r x L-132*(x-L))≥0 := by
  obtain ⟨e,f,g⟩:=extent s i
  have a:=s.hr;have b:=s.hl
  have t : 396*excess r x L+133500*shell r x L≥0 ∧
      132*275*excess r x L+133500*(88*shell r x L-132*(x-L))≥0 := by
    unfold excess ht ramp shell extra slot
    rcases g with g|g|g <;> omega
  have :=Int.mul_nonneg (show 0≤r-92 by omega) t.1
  unfold roof;grind

theorem raised (s : Gate r L x y z R p q w) (i : p+q+w≤24) (l : L≤x)
    (d : 5*(x-L)≤28*r) :
    890*(x-L)≤ht r x L ∧
    132*(3*r-1)*excess2 r x L+14685000*(roof r x L-132*(x-L))≥0 := by
  obtain ⟨e,f,g⟩:=extent s i
  have a:=s.hr;have b:=s.hl
  have t : 396*excess2 r x L+14685000*shell r x L≥0 ∧
      132*275*excess2 r x L+14685000*(88*shell r x L-132*(x-L))≥0 := by
    unfold excess2 ht ramp shell extra slot
    omega
  have :=Int.mul_nonneg (show 0≤r-92 by omega) t.1
  constructor
  · unfold ht ramp;omega
  unfold roof;grind
end E612.Ibis
