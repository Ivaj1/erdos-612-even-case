import DeltaShort
namespace E612.Delta
open Large
set_option maxHeartbeats 8500000
set_option maxRecDepth 8000
variable {t P H A B p q u v z w x y f g : Int}

theorem third (ht : 57≤t) (h : (8*t-5*P=2 ∧ H=2) ∨ (-2≤8*t-5*P ∧ 8*t-5*P≤1 ∧ H=1))
    (h1 : u=(24*t+H)/23) (h2 : B=2*u) (h3 : A=8*t+3*H-3*P-B)
    (h4 : p=max ((A+1)/2) ((8*t+3*H-4*A+4)/5))
    (h5 : v=max ((8*t-H-u+3)/4) ((5*u-H+2)/3)) :
    Counter 3 t := by
  let z:=H+v-u
  let w:=v+z-B
  apply pattern (H:=H) (P:=P) (A:=A) (B:=B) (p:=p) (q:=p+A-H) (u:=u) (v:=v) (z:=z) (w:=w)
  · have a : -2≤8*t-5*P ∧ 8*t-5*P≤2 ∧ 1≤H ∧ H≤2 ∧ 8*t-5*P≤H := by clear h2 h3 h4 h5;omega
    clear h
    apply thirdCaps ht a _ h2 h3 _ _ rfl rfl rfl
    · clear h4 h5;omega
    · clear h5;omega
    clear h4;omega
  rcases h with ⟨e,rfl⟩|⟨e,h,rfl⟩
  all_goals try omega
  all_goals grind -ring (liaSteps := 30000)

theorem three (ht : 57≤t) : Counter 3 t := by
  let P:=(8*t+2)/5
  let H:=if 8*t-5*P=2 then (2:Int) else 1
  let u:=(24*t+H)/23
  let B:=2*u
  let A:=8*t+3*H-3*P-B
  have h : (8*t-5*P=2 ∧ H=2) ∨ (-2≤8*t-5*P ∧ 8*t-5*P≤1 ∧ H=1) := by
    unfold H P;split <;> omega
  exact third ht h (u:=u) (B:=B) (A:=A) rfl rfl rfl rfl rfl
end E612.Delta
