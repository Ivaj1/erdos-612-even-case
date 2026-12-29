import ChannelOverlap
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

variable {i a d C D X Y K : Int}

/-- The three generators of the obstruction to joining the two step types. -/
def Coin (n : Int) : Prop :=
  ∃ a b c : Int, 0≤a ∧ 0≤b ∧ 0≤c ∧ n=14*a+18*b+75*c

theorem nilCoin : Coin 0 := ⟨0,0,0,by omega,by omega,by omega,rfl⟩

theorem merge {n j : Int} (h : Coin n) (k : Coin j) : Coin (n+j) := by
  obtain ⟨a,b,c,_,_,_,_⟩ := h
  obtain ⟨u,v,w,_,_,_,_⟩ := k
  exact ⟨a+u,b+v,c+w,by omega,by omega,by omega,by omega⟩

theorem many (j : Int) (h : 48≤j) : Coin (2*j) := by
  let b := (4*j)%7
  have g : (j-9*b)%7=0 := by unfold b;omega
  have f : 9*b≤j := by unfold b;omega
  refine ⟨(j-9*b)/7,b,0,by omega,by unfold b;omega,by omega,by omega⟩

theorem make {n : Int} (h : Coin n) :
    ∃ a b c : Int, 0≤a ∧ 0≤b ∧ 0≤c ∧ c≤1 ∧ n=14*a+18*b+75*c := by
  obtain ⟨a,b,c,_,_,_,_⟩ := h
  exact ⟨a+3*(c/2), b+6*(c/2), c%2, by omega,by omega,by omega,by omega,by omega⟩

theorem exactSlack (first : X≤9*K) (cap : 7*K≤5*r+Y)
    (up : r-8≤C-12*D) (lo : 14*r+44≤C+14*D) :
    Coin (r-188-14*(X-C)-18*(D-Y)) := by
  let a := 9*K-X
  let b := 5*r+Y-7*K
  let f := C-12*D-r+8
  let k := 2*D-r-4
  have h : 0≤a ∧ 0≤b ∧ 0≤f ∧ 0≤f+13*k := by unfold a b f k;omega
  have e : r-188-14*(X-C)-18*(D-Y)=14*(a+f)+18*b+75*k := by
    unfold a b f k;omega
  by_cases j : 0≤k
  · exact ⟨a+f,b,k,by omega,by omega,j,e⟩
  exact ⟨a+f+12*k,b-k,-k,by omega,by omega,by omega,by omega⟩

theorem trigger (s : Window 9 r L x y z R 14 13 1) :
    r-8≤R-12*z ∧ 14*r+44≤R+14*z ∧ 6*r+12≤R-2*z ∧ 89*r+188≤14*R-18*z := by
  have := s.triple;have := s.left;have :=s.right;have :=s.first;have :=s.last;omega

end E612.Channel
