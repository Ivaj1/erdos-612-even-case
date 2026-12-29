import DeltaTwin
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


def island (r t h H K J a : Int) : Prop :=
  let d:=t*(3*r-1)
  let P:=(d-H+2*r-2)/(2*r-1)
  let k:=2*r-h
  let A:=d+1-H
  let den:=K*(2*r-K)+2*r-1
  let X:=K*((d+(2*r-K-1)*H+den-1)/den)+a
  let Z:=A-(P-1)*k-X
  let p:=max ((X+K-1)/K) ((d+(2*r-K-1)*H-(2*r-K+1)*X+2*r-K-2)/(2*r-K-1))
  let u:=(Z+J-1)/J
  let v:=max ((d+u-Z-H+2*r-J-1)/(2*r-J)) ((J*Z+(J-1)*(u-H)+2*J-2)/(2*J-1))
  let z:=H+v-u
  let w:=v+z-Z
  2≤r ∧ 1≤t ∧ 2≤P ∧ 1≤H ∧ H≤r ∧ H≤2*d ∧ A+P-1≤2*r*P ∧ A≤2*d ∧
  0≤k ∧ X+Z+(P-1)*k=A ∧ A-X≤(2*r-H)*P ∧ A-Z≤(2*r-H)*P ∧
  X+H≤d ∧ Cap r t H K p X ∧ test r t Z H u v w J ∧
  2*(1-t+(2*P+1-3*t)*k)+(3*p+X-H-3*t)+((u+v+w-3*t)+(u+v+w-3*t))<0

theorem islands (s : island r t h H K J a) : Counter r t := by
  unfold island at s
  extract_lets d P k A den X Z p u v z w at s
  obtain ⟨r0,t0,p0,h0,h1,h2,j0,j1,k0,k1,x1,z1,x2,g1,g2,g3⟩:=s
  have setup : Seat.Setup r t P H A := ⟨r0,t0,p0,h0,h1,h2,rfl,j0,j1⟩
  have f:=useTest g2
  rw [show Z+w-v=H+v-u by unfold w z;omega] at f
  exact pairGap setup k0 k1 x1 z1 g3 (apex h0 x2 g1) (f.join f.rev)

end E612.Delta
