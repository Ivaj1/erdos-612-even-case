import LakeOuter
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

def bill (r x h : Int) := 13*pay r x h+84*fee (66*r) x h-84*fee (90*r) x h
def account (r A B h : Int) := 156*(A+10*B)+21*arch r A-bill r A h

theorem archStep (s : Step r L x y z R p q w) (a : L≤x) :
    0≤52*(R-x+10*(z-L))+7*(arch r R-arch r x)+4*(price r x*(p+q+w-27)) := by
  have v := localCost s a
  have t := s.right;have f := s.left;have :=s.hr
  have m : (2*x≤11*r ∨ 15*r<2*x) → price r x=13*rate r x := by
    intro g;unfold price;(repeat' split) <;> omega
  by_cases g : 2*x≤11*r
  · rw [m (.inl g),Int.mul_assoc]
    unfold arch;omega
  by_cases j : 2*x≤15*r
  · have u : price r x=370 := by unfold price rate;(repeat' split) <;> omega
    rw [u]
    by_cases h : p+q+w≤26
    · have := middleLoss s (by omega) h
      have := lowTotal s (by omega)
      unfold arch;omega
    have := middleGain s j (by omega)
    have z : rate r x=22 := by unfold rate;(repeat' split) <;> omega
    rw [z] at v
    unfold arch;omega
  rw [m (.inr (by omega))]
  have z : rate r x=41 := by unfold rate;(repeat' split) <;> omega
  have := far s (by omega)
  rw [z] at v ⊢
  unfold arch;omega

theorem chargeBill (hr : 16≤r) (i : 0≤h) (j : m≤h) (l : R≤x+m) :
    bill r R (h-m)≤bill r x h-12*(price r x*m) := by
  have := shift i j l (12*r)
  have := shift i j l (20*r)
  have := shift i j l (27*r)
  have := shift i j l (40*r)
  have := shift i j l (66*r)
  have := shift i j l (90*r)
  unfold bill pay price rate
  (repeat' split) <;> omega

theorem archWalk (t : Below r A B C D M N h) :
    account r A B h≤account r C D (h-M) := by
  induction t with
  | stop a b => simp
  | @move L x y z R p q w C D M N h a b s t ih =>
    have := archStep s.toStep a
    have := horizontal s.toStep a;have :=s.right
    have := chargeBill (R:=R) (x:=x) (m:=p+q+w-27) s.hr b
      (by have := (roof t).1;omega) (by omega)
    rw [show h-(p+q+w-27+M)=h-(p+q+w-27)-M by omega]
    unfold account at ih ⊢
    omega
end E612.Lake
