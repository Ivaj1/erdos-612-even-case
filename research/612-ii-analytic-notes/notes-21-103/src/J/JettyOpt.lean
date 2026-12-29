import JettyMin
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

theorem unpack (g : Track r upper A B C D M N) (b : 1≤B) (e : sector r A B) :
    ∃ n a l t, Trail r n a l t ∧ (∀ i, i<n → t i<118) ∧ a 0=A ∧ l 0=B ∧ a n=C ∧ l n=D ∧ mass a l t n=M := by
  induction g with
  | @stop A B h =>
    refine ⟨0,fun _ => A,fun _ => B,fun _ => 0,⟨fun _ _=> ⟨b,h,e⟩,fun _ _=>by omega⟩,fun _ h=>by omega,rfl,rfl,rfl,rfl,?_⟩
    unfold mass;rw [HalfCore.total];omega
  | @move L x y z R p q w C D M N h lim s g ih =>
    obtain ⟨n,a,l,t,u,cap,v,b0,g1,g2,m⟩:= ih s.hz s.finish
    refine ⟨n+1,push x a,push L l,push q t,?_,?_,rfl,rfl,g1,g2,?_⟩
    · constructor
      · intro j dj
        cases j with
        | zero => exact ⟨b,h,e⟩
        | succ j => exact u.on j (by omega)
      intro j dj
      cases j with
      | zero =>
        simp only [push,v,b0]
        exact fixed s
      | succ j => exact u.go j (by omega)
    · intro j bj
      cases j with
      | zero => exact lim
      | succ j => exact cap j (by omega)
    unfold mass at m ⊢
    rw [HalfCore.total,shift t q 0 n]
    simp only [push]
    have := s.right;have := s.left
    omega


structure Core (r : Int) (n : Nat) (a b t : Series) : Prop where
  line : Trail r n a b t
  best : Best r (a 0) (b 0) (a n) (b n) (mass a b t n)
  cap : ∀ i, i<n → t i<118
  bottom : least r n t a b

theorem obtainCore (g : miss r) : ∃ n a b t, Core r n a b t := by
  obtain ⟨A,B,C,D,M,w⟩:=select g
  obtain ⟨N,u⟩:=w.reach
  obtain ⟨n,a,b,t,s,c,e,l,v,k,h⟩:=unpack (compress topHalf u) w.pos w.inside
  obtain ⟨x,y,j,g1⟩:=Shore.bottom s
  obtain ⟨j1,j2,j3,j4⟩:=j.same
  refine ⟨n,x,y,t,j.line,?_,c,g1⟩
  rwa [sameMass j,j1,j2,j3,j4,e,l,v,k,h]

theorem loss (c : Core r n a b t) : Loss r n a b t := by
  obtain ⟨y,z,R,p,q,w,_,h,e,g,f⟩:=c.best.exitStep
  exact ⟨c.line,⟨y,z,R,p,q,w,h,e,g,f⟩⟩

theorem costLine (s : Trail r n a b t) :
    4*(n:Int)≤cost (a 0) (b 0) (a n) (b n) (mass a b t n) := by
  have := Shore.past s (by omega : 0≤n)
  have : mass a b t 0=0 := by unfold mass;rw [HalfCore.total];omega
  unfold cost;omega
end E612.Jetty
