import DeltaPair
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


theorem arm (g : Spec r t n P b H C j K M)
    (i : 1≤m) (l : m≤n) (s0 : ready H n P C M b x y m u)
    (t0 : m*(P+j)≤u) (t1 : u≤m*(P+j+1)) :
    ∃ Z, Walk r t x y Z Z (m*(3*b-3*t)+u) := by
  obtain ⟨k,kk⟩ : ∃ k : Nat, m=(k:Int)+1 := ⟨(m-1).toNat,by omega⟩
  induction k generalizing m x y u with
  | zero =>
    have l0 : m=1 := by omega
    subst m
    obtain ⟨R,Z,f,h⟩:=enter g i l s0 (v:=u) (by grind) (by grind) (by omega)
    unfold ready at h
    rw [show R=Z by omega] at f
    exact ⟨Z,by simpa using f⟩
  | succ k ih =>
    let v:=if m*(P+j)=u then P+j else P+j+1
    have :=g.route;have :=g.range
    have v0 : P+j≤v ∧ v≤P+j+1 ∧ v≤u ∧
        (m-1)*(P+j)≤u-v ∧ u-v≤(m-1)*(P+j+1) := by
      have :=Int.mul_nonneg (show 0≤m-1 by omega) (show 0≤P+j by omega)
      have q0 : (m-1)*(P+j)=m*(P+j)-(P+j) := by grind
      have q1 : (m-1)*(P+j+1)=m*(P+j)+m-(P+j+1) := by grind
      have q2 : m*(P+j+1)=m*(P+j)+m := by grind
      unfold v;split <;> omega
    obtain ⟨R,Z,f,h⟩:=enter g i l s0 v0.1 v0.2.1 v0.2.2.1
    obtain ⟨Y,y0⟩:=ih (m:=m-1) (u:=u-v) (by omega) (by omega) h
      v0.2.2.2.1 v0.2.2.2.2 (by omega)
    have h0:=f.join y0
    rw [show 3*b-3*t+v+((m-1)*(3*b-3*t)+(u-v))=m*(3*b-3*t)+u by grind] at h0
    exact ⟨Y,h0⟩

theorem cycle (g : Spec r t n P b H C j K M) (l : Seat.Setup r t P H A)
    (len : 0≤k) (rest : 2*(2*n*P+C+H)+(P-1)*k=A)
    (side : A-(2*n*P+C+H)≤(2*r-H)*P)
    (cost : 1-t+(2*P+1-3*t)*k+2*n*(3*b-3*t)+2*n*P+C<0) :
    Counter r t := by
  have :=g.range;have :=g.route
  let D := n*P+C/2
  have base : 2*D=2*n*P+C := by
    have : 2*n*P=2*(n*P) := by grind
    unfold D;omega
  obtain ⟨Y,a⟩:=arm g (m:=n) (u:=D) (x:=2*n*P+C+H) (y:=H)
    (by omega) (by omega) (by unfold ready;grind) (by grind) (by grind)
  apply Lane.close (n:=k) (D:=2*n*P+C) (x:=Y) (g:= -(n*(3*b-3*t)+D))
    l len rest side (by grind)
  simpa using a
end E612.Delta
