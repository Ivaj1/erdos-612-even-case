import LakeFinal
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

theorem equality (s : Step r L x y z R p q w) (g : 15*r<2*x)
    (e : R-x+10*(z-L)+rate r x*(p+q+w-27)≤0) :
    p=15 ∧ q=12 ∧ w=1 ∧ R=x-11 ∧ z=L-3 ∧ 11*(L-3)≤x-3*r-3 := by
  have hr:=s.hr;have :=s.hp;have :=s.hw;have :=low s;have :=s.left;have :=s.right
  have f : rate r x=41 := by unfold rate;(repeat' split) <;> omega
  rw [f] at e
  have v : 27≤p+q+w := by
    by_cases h : p+q+w≤26
    · have := (size s h).2.2.1;omega
    omega
  have j : p=15 ∧ q=12 ∧ w=1 := by omega
  obtain ⟨rfl,rfl,rfl⟩:=j
  have := s.last;have :=s.triple;omega

theorem must (g : 15*r<2*A) (f : A≠C) (t : Below r A B C D h N h)
    (e : 12*(A+10*B)-pay r A h=12*(C+10*D)) :
    11*(B-3)≤A-3*r-3 := by
  have v : ∀ M N H, Below r A B C D M N H → M=H →
      12*(A+10*B)-pay r A H=12*(C+10*D) → 11*(B-3)≤A-3*r-3 := by
    intro M N H path hh ee
    cases path with
    | stop => omega
    | @move L x y z R p q w C D M N h a b s t =>
      have u := book s.toStep a b (by have := (roof t).1;omega)
      have v := walk t
      have d : H-(p+q+w-27)-M=0 := by omega
      rw [d] at v
      unfold credit at u v
      rw [zero] at v
      have l := equality s.toStep g (by omega)
      omega
  exact v _ _ _ t rfl e
end E612.Lake
