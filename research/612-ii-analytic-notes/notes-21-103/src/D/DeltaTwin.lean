import DeltaFinal
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


set_option maxRecDepth 8000

def test (r t x y p q w K : Int) : Prop :=
  let Z:=y+q-p
  let Y:=t*(3*r-1)+p-x-y
  1≤K ∧ K≤r ∧ 1≤p ∧ 1≤q ∧ 1≤w ∧
  1≤x ∧ x≤K*p ∧ x≤2*(t*(3*r-1)) ∧
  1≤Z ∧ Z≤K*w ∧ Z≤2*(t*(3*r-1)) ∧
  1≤Y ∧ Y≤(2*r-K)*q ∧ Y≤2*(t*(3*r-1))

theorem useTest (i : test r t x y p q w K) : Walk r t x y (x+w-q) (y+q-p) (p+q+w-3*t) := by
  unfold test at i
  exact Gulf.step (K:=K) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

def twin (r t K J a : Int) : Prop :=
  let d:=t*(3*r-1)
  let P:=(d+2*r-2)/(2*r-1)
  let e:=(2*r-1)*P-d
  let H:=1+((3*(2*r-8-e-3))%4)
  let C:=(2*r-8-e-3*H)/2
  let b:=P-t-(2*r+e-H)/8
  let X:=H+4*P+C
  let p:=(X+K-1)/K
  let q:=b+P+C/4+a
  let w:=2*b-p
  let R:=X+w-q
  let z:=H+q-p
  let u:=(R+J-1)/J
  let v:=b+2*P+C/2-(q-b)
  let l:=2*b-u
  let k:=2*r-9
  let A:=d+1-H
  2≤r ∧ 1≤t ∧ 2≤P ∧ 1≤H ∧ H≤r ∧ H≤2*d ∧ A+P-1≤2*r*P ∧ A≤2*d ∧
  0≤k ∧ 2*X+(P-1)*k=A ∧ H≤4 ∧ A-X≤(2*r-4)*P ∧ R+l-v=z+v-u ∧
  1-t+(2*P+1-3*t)*k+2*(p+q+w-3*t+(u+v+l-3*t))<0 ∧
  test r t X H p q w K ∧ test r t R z u v l J

theorem doubles (s : twin r t K J a) : Counter r t := by
  unfold twin at s
  extract_lets d P e H C b X p q w R z u v l k A at s
  obtain ⟨r0,t0,p0,h0,h1,h2,j0,j1,k0,k1,h4,k2,z0,g0,g1,g2⟩:=s
  have setup : Seat.Setup r t P H A := ⟨r0,t0,p0,h0,h1,h2,rfl,j0,j1⟩
  have f:=(useTest g1).join (useTest g2)
  rw [z0] at f
  have :=Int.mul_nonneg (by omega : 0≤4-H) (by omega : 0≤P)
  apply Lane.close (n:=k) (D:=X-H) (x:=z+v-u) (g:= -(p+q+w-3*t+(u+v+l-3*t)))
    setup k0 (by omega) (by grind) (by omega)
  simpa only [Int.sub_add_cancel,Int.neg_neg] using f
end E612.Delta
