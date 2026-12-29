import TideCross
import BasinHead
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



open Reef
def entry (r A B : Int) : Prop := ∀ X Y h N y z R p q w,
    Below r A B X Y h N h → Window r Y X y z R p q w → p+q+w≤26 →
    2*potential r X Y≤420000*units r*(2*h-tag r A B)

def covered (r x L m v : Int) : Prop :=
    if m<0 then 2*potential r x L≤420000*units r*v else -m≤v

def secured (r A B : Int) : Prop := ∀ L x y z R p q w I J,
  Road r Bank.upper A B x L I J → Window r L x y z R p q w → R≤z →
  covered r x L (p+q+w-27) (2*I-tag r A B)

theorem descend (hr : 26≤r) (g : 1≤B) (v : entry r A B) : secured r A B := by
  intro L x y z R p q w I J t s a
  obtain ⟨X,Y,h,k,u,j,i,b,f,e,_⟩:=splitPath t
  obtain ⟨U,V,M,N,o,t0,t1,t2⟩:=Basin.lastPeak b f
  have r0 : 0<420000*units r := by unfold units;split <;> omega
  have d : L≤x := (Bank.ends t).2.1
  have h0 : 2*potential r U V≤420000*units r*(2*h-tag r A B) ∨
      (U=x ∧ V=L ∧ k=0 ∧ 27≤p+q+w) := by
    rcases t2 with ⟨rfl,rfl,rfl⟩|⟨_,_,_,_,_,_,win,low⟩
    · by_cases c : 27≤p+q+w
      · exact Or.inr ⟨rfl,rfl,rfl,c⟩
      exact Or.inl (v _ _ _ _ _ _ _ _ _ _ t0 s (by omega))
    exact Or.inl (v _ _ _ _ _ _ _ _ _ _ t0 win low)
  unfold covered
  rcases h0 with val|⟨rfl,rfl,rfl,h1⟩
  · have :=allStages t1
    have d1 : 2*potential r x L≤420000*units r*(2*I-tag r A B) := by rw [e];grind
    split
    · exact d1
    have d2:0≤2*I-tag r A B := by
      apply Int.le_of_mul_le_mul_left _ r0
      have :=(lip s.hr (by have :=s.hL;omega) d).1
      rw [Int.mul_zero];omega
    omega
  split
  · omega
  have f0 : Bank.share (U-V) (z-R) (p+q+w-27) (2*h-tag r A B) := by
    by_cases q0 : Bank.share (U-V) (z-R) (p+q+w-27) (2*h-tag r A B)
    · exact q0
    have :=(noRefund hr g t0 s a q0).2
    unfold spare at this;omega
  unfold Bank.share at f0;omega

theorem once (s : Window r L x y z R p q w) (a : R≤z)
    (b : covered r x L (p+q+w-27) v) : 0≤v+2*(p+q+w-27)+(z-R) := by
  have :=s.hr
  have r0 : 0<420000*units r := by unfold units;split <;> omega
  unfold covered at b
  split at b
  · have :=crossing s.toStep (by omega)
    have :=(lip s.hr (by have :=s.hR;omega) a).2
    apply Int.le_of_mul_le_mul_left _ r0
    grind
  omega

theorem twicePaid (s : Window r L x y z R p q w)
    (b : covered r x L (p+q+w-27) v) (c : covered r z R (p+q+w-27) u) :
    0≤v+2*(p+q+w-27)+u := by
  have :=s.hr
  have r0 : 0<420000*units r := by unfold units;split <;> omega
  unfold covered at b c
  by_cases i : p+q+w-27<0
  · rw [ite_eq_left i] at b c
    have :=crossing s.toStep (by omega)
    apply Int.le_of_mul_le_mul_left _ r0
    grind
  rw [ite_eq_right i] at b c;omega
end E612.Tide
