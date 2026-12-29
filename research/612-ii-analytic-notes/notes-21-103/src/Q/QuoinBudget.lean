import QuoinCap
namespace E612.Quoin
open Large HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C V : Pt} {xs ys : List Pt} {i n : Nat}

def ceilT (r t : Int) := num (t*(3*r-1)) (4*r-4)
structure Clock (r t T j : Int) : Prop where
  range : Range r t
  pay : t≤2*T
  pos : 1≤T
  cap : 2*T<t*(3*r-1)
  enough : t*(3*r-1)≤(4*r-4)*T
  start : 0≤j
  stop : 2*j<t*(3*r-1)

theorem canonical (h : Range r t) (l : 0≤j) (u : 2*j<t*(3*r-1)) :
    Clock r t (ceilT r t) j := by
  have hr:=h.hr;have ht:=h.ht;have w:=degree h
  have e:=ceil_spec (show 1≤t*(3*r-1) by omega) (show 1≤4*r-4 by omega)
  unfold ceilT
  generalize num (t*(3*r-1)) (4*r-4)=T at *
  have a : t≤2*T := by
    by_cases c : 2*T<t
    · have :=Int.mul_le_mul_of_nonneg_right (show 2*T≤t by omega) (show 0≤3*r-1 by omega)
      have :=Int.mul_pos (show 0<T by omega) (show 0<2*r+2 by omega);grind
    omega
  have b : 2*T<t*(3*r-1) := by
    have :=Int.mul_nonneg (show 0≤4*r-8 by omega) (show 0≤T-1 by omega);grind
  exact ⟨h,a,e.1,b,by rw [Int.mul_comm (4*r-4)];exact e.2.2.1,l,u⟩

def bound (T j L x : Int) := max T (max (L-j) (L+j-x))

theorem shared (h : Clock r t T j) (p : ¬Counter r t) (a : arc r t L x z R b) :
    t-bound T j L x-bound T j R z≤b := by
  have hr:=h.range.hr;have t1:=h.start;have t2:=h.stop
  have t3:=h.pos;have t4:=h.cap
  have v:=a.1.1;have w:=a.2.1.1
  have m : 1≤x ∧ 1≤z := by
    obtain ⟨_,_,_,_,_,_,_,_,x0,z0,_,s,u,_⟩:=a
    have :=s.1.1;have :=u.1.1;omega
  let f:=bound T j L x+bound T j R z-L-R
  have e : Cover r t L x z R f := by
    have g : 2*T≤R+f+L := by unfold f bound;omega
    refine ⟨by unfold f bound;omega,by unfold f bound;omega,by unfold f bound;omega,by unfold f bound;omega,by omega,?_⟩
    have :=Int.mul_le_mul_of_nonneg_left g (show 0≤2*r-2 by omega)
    have :=h.enough;grind
  have :=reserve h.range p a e
  unfold f at this;omega

def refund (r t T L x z R : Int) :=
  max (2*T) (L+R-min (t*(3*r-1)-1) (min x z))

theorem returnCost (h : Clock r t T j) (p : ¬Counter r t) (a : arc r t L x z R b) :
    t-refund r t T L x z R≤b := by
  have hr:=h.range.hr;have t3:=h.pos;have t4:=h.cap
  have v:=a.1.1;have w:=a.2.1.1
  have m : 1≤x ∧ 1≤z := by
    obtain ⟨_,_,_,_,_,_,_,_,x0,z0,_,s,u,_⟩:=a
    have :=s.1.1;have :=u.1.1;omega
  let f:=refund r t T L x z R-L-R
  have e : Cover r t L x z R f := by
    have g : 2*T≤R+f+L := by unfold f refund;omega
    refine ⟨by unfold f refund;omega,by unfold f refund;omega,by unfold f refund;omega,
      by unfold f refund;omega,by omega,?_⟩
    have :=Int.mul_le_mul_of_nonneg_left g (show 0≤2*r-2 by omega)
    have :=h.enough;grind
  have :=reserve h.range p a e
  unfold f at this;omega
end E612.Quoin
