import ChannelLine
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

variable {i j0 k n : Nat}
variable (s : Line r n)


theorem cutDrop (lo : i≤k) (hi : k≤n) :
    0≤5*((s.A i-s.B i)-(s.A k-s.B k))+6*(s.T k-s.T i) := by
  induction k with
  | zero => have : i=0 := by omega
            subst i;omega
  | succ k ih =>
    by_cases e : i=k+1
    · subst i;omega
    have := ih (by omega) (by omega)
    have := drift (s.step k hi);have := s.cost k hi
    omega

theorem frontDrop (lo : i≤k) (hi : k≤n) (neg : s.T k<s.T i) :
    4*(s.B i-s.A i)<27*r := by
  induction k with
  | zero => have : i=0 := by omega
            subst i;omega
  | succ k ih =>
    have := s.cost k hi
    by_cases e : s.T (k+1)<s.T k
    · have := redGap (flip (s.step k hi)) (by omega)
      have := cutDrop s lo hi
      omega
    have j : i≠k+1 := by intro he;subst i;omega
    exact ih (by omega) (by omega) (by omega)

theorem endDrop {i : Nat} (lo : i≤k) (hi : k≤n) (neg : s.T k<s.T i) :
    4*(s.A k-s.B k)<27*r := by
  by_cases e : i=k
  · subst i;omega
  have f := s.step i (by omega)
  have :=s.cost i (by omega)
  by_cases j : s.T (i+1)<s.T i
  · have := redGap f (by omega)
    have := cutDrop s lo hi
    omega
  exact endDrop (i:=i+1) (by omega) hi (by omega)
termination_by k-i
decreasing_by omega

theorem upTo (small : r<1010) (lo : i≤k) (hi : k<n) (u : forward s k) :
    s.T i≤s.T (k+1) := by
  by_cases t : odd 9 (s.P k) (s.Q k) (s.W k)
  · have a := s.step k hi;have j := s.cost k hi
    rw [t.2.1,t.2.2.1,t.2.2.2] at a j
    have := positive (appendEnd s (Ends.last a) lo (by omega)) small;omega
  have h:=highGap (s.step k hi) u t
  by_cases e : s.T (k+1)<s.T i
  · have := endDrop s (show i≤k+1 by omega) hi e;omega
  omega

theorem fromHere (small : r<1010) (lo : i<k) (hi : k≤n) (u : reverse s i) :
    s.T i≤s.T k := by
  by_cases t : odd 9 (s.W i) (s.Q i) (s.P i)
  · have a := flip (s.step i (by omega));have j := s.cost i (by omega)
    rw [t.2.1,t.2.2.1,t.2.2.2] at a j
    have := positive (reflectEnd s (Ends.last a) lo hi) small;omega
  have h := highGap (flip (s.step i (by omega))) u t
  by_cases e : s.T k<s.T i
  · have := frontDrop s (show i≤k by omega) hi e;omega
  omega
end E612.Channel
