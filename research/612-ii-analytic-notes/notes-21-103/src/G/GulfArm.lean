import GulfRamp
namespace E612.Gulf
open Large
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J : Int}

theorem arm (s : Ramp r t n P p w b H C j K) (base : 2*D=2*n*P+C)
    (i : 1≤m) (u0 : m≤n) (lower : m*(P+j)≤u) (upper : u≤D)
    (taken : (n-m)*(P+j)≤D-u) :
    Walk r t (H+D+u-(n-m)*(p-b)) (H+D-u-(n-m)*(p-b))
      (H+D-n*(p-b)) (H+D-n*(p-b)) (m*(3*b-3*t)+u) := by
  have f := s.route;have z := s.range
  obtain ⟨k,kk⟩ : ∃ k : Nat, m=(k:Int)+1 := ⟨(m-1).toNat,by omega⟩
  induction k generalizing m u with
  | zero =>
    have l : m=1 := by omega
    clear kk
    subst m
    have a := enter s base i u0 lower upper taken (v:=u) (by grind) (by grind) rfl rfl
    rw [show H+D+u-(n-1)*(p-b)+w-(b+u)=H+D-n*(p-b) by grind,
        show H+D-u-(n-1)*(p-b)+(b+u)-p=H+D-n*(p-b) by grind,
        show p+(b+u)+w-3*t=1*(3*b-3*t)+u by grind] at a
    exact a
  | succ k ih =>
    have a := enter s base i u0 lower upper taken (v:=P+j) (by omega) (by grind) rfl rfl
    have d := ih (m:=m-1) (u:=u-(P+j)) (by omega) (by omega) (by grind) (by omega)
      (by grind) (by omega)
    rw [show H+D+u-(n-m)*(p-b)+w-(b+(P+j))=H+D+(u-(P+j))-(n-(m-1))*(p-b) by grind,
        show H+D-u-(n-m)*(p-b)+(b+(P+j))-p=H+D-(u-(P+j))-(n-(m-1))*(p-b) by grind] at a
    have g:=a.join d
    rw [show p+(b+(P+j))+w-3*t+((m-1)*(3*b-3*t)+(u-(P+j)))=m*(3*b-3*t)+u by grind] at g
    exact g

theorem cycle (s : Ramp r t n P p w b H C j K) (l : Seat.Setup r t P H A)
    (len : 0≤k) (rest : 2*(2*n*P+C+H)+(P-1)*k=A)
    (side : A-(2*n*P+C+H)≤(2*r-H)*P)
    (cost : 1-t+(2*P+1-3*t)*k+2*n*(3*b-3*t)+2*n*P+C<0) :
    Counter r t := by
  have z := s.range;have := s.route
  let D := n*P+C/2
  have base : 2*D=2*n*P+C := by
    have : 2*n*P=2*(n*P) := by grind
    unfold D;omega
  have a := arm s base (m:=n) (u:=D) (by omega) (by omega) (by grind) (by omega) (by grind)
  apply Lane.close (n:=k) (D:=2*n*P+C) (x:=H+D-n*(p-b)) (g:= -(n*(3*b-3*t)+D))
    l len rest side (by grind)
  rw [show H+D+D-(n-n)*(p-b)=2*n*P+C+H by grind,
      show H+D-D-(n-n)*(p-b)=H by grind] at a
  simpa using a
end E612.Gulf
