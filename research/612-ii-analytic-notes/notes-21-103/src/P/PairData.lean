import LargePort
namespace E612.Pairing
open E612.Large
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {t P H A B p q u v z w x y f g : Int}

structure Params (t P H A B p q u v z w : Int) : Prop where
  low : 22≤t
  top : P=8*t/5
  height : H=max 1 (8*t-5*P)
  first : A=(2*(8*t+3*H)+6)/13
  next : B=8*t+3*H-3*P-A
  l : p=max ((A+1)/2) ((8*t+3*H-5*A+2)/3)
  c : q=p+A-H
  b : u=(B+1)/2
  m : v=max ((8*t-H+u-B+3)/4) ((2*B+u-H+2)/3)
  k : z=H+v-u
  z0 : w=v+z-B

theorem explicit (h : 22≤t) : ∃ P H A B p q u v z w, Params t P H A B p q u v z w := by
  let P:=8*t/5; let H:=max 1 (8*t-5*P)
  let A:=(2*(8*t+3*H)+6)/13; let B:=8*t+3*H-3*P-A
  let p:=max ((A+1)/2) ((8*t+3*H-5*A+2)/3)
  let u:=(B+1)/2;let v:=max ((8*t-H+u-B+3)/4) ((2*B+u-H+2)/3)
  let z:=H+v-u
  exact ⟨P,H,A,B,p,p+A-H,u,v,z,v+z-B,h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


structure Facts (t P H A B p q u v z w : Int) : Prop where
  low : 22≤t
  top : 0≤8*t-5*P ∧ 8*t-5*P≤4
  height : 1≤H ∧ H≤4 ∧ 8*t-5*P≤H ∧ H≤8*t-5*P+1
  first : -6≤13*A-16*t-6*H ∧ 13*A-16*t-6*H≤6
  next : B=8*t+3*H-3*P-A
  l : A≤2*p ∧ 8*t+3*H-5*A≤3*p ∧ 2*p≤A+3
  c : q=p+A-H
  b : B≤2*u ∧ 2*u≤B+1
  m : 8*t-H+u-B≤4*v ∧ 2*B+u-H≤3*v ∧ v≤2*t+u+B
  k : z=H+v-u
  z0 : w=v+z-B

theorem facts (s : Params t P H A B p q u v z w) : Facts t P H A B p q u v z w := by
  rcases s with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
  have l : -6≤13*A-16*t-6*H ∧ 13*A-16*t-6*H≤6 := by
    clear i h g f e c b j k;omega
  have t1 : 0≤8*t-5*P ∧ 8*t-5*P≤4 := by clear i h g f e c j k d;omega
  have h1 : 1≤H ∧ H≤4 ∧ 8*t-5*P≤H ∧ H≤8*t-5*P+1 := by
    clear i h g f e j k d b;omega
  clear b c d
  refine ⟨a,t1,h1,l,e,?_,g,?_,?_,j,k⟩
  · clear i h j k;omega
  · clear i f;omega
  clear f
  have hu : B≤2*u ∧ 2*u≤B+1 := by clear i;omega
  clear h;omega
end E612.Pairing
