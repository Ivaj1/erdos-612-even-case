import GulfJoin
namespace E612.Gulf
open Large
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J : Int}

theorem narrow (hr : 4≤r) (ht : 1≤t)
    (lo : t*(3*r-1)-1≤(2*r-1)*P) (hp : 2≤P)
    (link : X+Z+(P-1)*(2*r-3)=t*(3*r-1))
    (ok : Cap r t 1 j p X) (ok' : Cap r t 1 J w Z)
    (loss : p+w+2*t-2*P+((2*r-1)*P-t*(3*r-1))+2*r-3<0) :
    Counter r t := by
  have := ok.2.1;have := ok'.2.1
  have := Int.mul_nonneg (show 0≤P-1 by omega) (show 0≤2*r-3 by omega)
  have s : Seat.Setup r t P 1 (t*(3*r-1)) := by constructor <;> grind
  have a := apex (by omega) (by omega) ok
  have b := apex (by omega) (by omega) ok'
  exact pairGap s (by omega) link (by omega) (by omega) (by grind) a b

def option (r t j J : Int) : Prop :=
  let d := t*(3*r-1)
  let P := (d+2*r-3)/(2*r-1)
  let p := (d+(2*r-j-1)+j*(2*r-j)+2*r-2)/(j*(2*r-j)+2*r-1)
  let X := j*p
  let Z := d-(P-1)*(2*r-3)-X
  let w := max ((Z+J-1)/J) ((d+2*r-J-1-(2*r-J+1)*Z+2*r-J-2)/(2*r-J-1))
  d-1≤(2*r-1)*P ∧ 2≤P ∧ Cap r t 1 j p X ∧ Cap r t 1 J w Z ∧
  p+w+2*t-2*P+((2*r-1)*P-d)+2*r-3<0

theorem short (hr : 4≤r) (ht : 1≤t) (f : option r t j J) : Counter r t := by
  unfold option at f
  obtain ⟨a,b,c,d,e⟩ := f
  exact narrow hr ht a b (by omega) c d e

set_option maxRecDepth 5200
end E612.Gulf
