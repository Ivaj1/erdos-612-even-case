import Finance
namespace E612.Center
open Seams Drift Bands Adaptive
set_option maxHeartbeats 6000000
variable {r L x y z R p q w A B C H m k i j t u v : Int} {f : Int → Rat}
theorem cut (a : Step r L x y z R p q w) (s : p+q+w<27) (hr : 71≤r) :
    let U := max 0 (2*(x+L)-15*r)
    3*(x+L)≤25*r ∧ 2*(x-L)≤15*r-21 ∧
    4*(x+L)+11*U ≤ J r x L ∧
    (L≤x → 2*(27*r-2*(x+L)-39)+U ≤ 2*Bands.slack r x L) := by
  have ⟨hq,ss,_⟩ := peak a s
  have ll := a.left
  have hw := a.hw
  have := coordinate a s
  have := a.hL
  dsimp
  unfold Bands.slack room2 J bend
  omega

theorem low (a : Step r L x y z R p q w) (s : m=p+q+w-27) (b : 1≤m) :
    (q=7 → 79≤m) ∧ (q=8 → 19≤m) ∧ (q=9 → 8≤m) ∧ (q=10 → 4≤m) := by
  have hr := a.hr
  obtain ⟨_,t,k,v⟩ := sum_pair a
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    subst q
    by_cases g : 79≤m
    · exact g
    have := nn (show 0≤98-p-w by omega) k
    grind
  · intro h
    subst q
    by_cases g : 19≤m
    · exact g
    have := nn (show 0≤37-p-w by omega) k
    grind
  · intro h
    subst q
    by_cases g : 8≤m
    · exact g
    have := nn (show 0≤25-p-w by omega) k
    grind
  · intro h
    subst q
    by_cases g : 4≤m
    · exact g
    have := nn (show 0≤20-p-w by omega) k
    grind

theorem allSteps (a : Step r L x y z R p q w) (s : m=p+q+w-27) (b : 1≤m) :
    leave r x L R z+leave r z R L x+52*max 0 (R-z-(x-L))≤122*m := by
  have := change a
  have := change (flip a)
  have := a.left
  have := a.right
  have := a.hp
  have := a.hw
  obtain ⟨g,_,_,_⟩ := sum_pair a
  obtain ⟨f1,f2,f3,f4⟩ := low a s b
  have := (minimum_cap a).2
  unfold loss at *
  omega

theorem thirteen (a : Step r L x y z R p q w) (s : m=p+q+w-27) (b : 1≤m)
    (h : 13≤q ∨ (12=q ∧ (2≤m ∨ (3≤p ∧ 3≤w))) ∨ (11=q ∧ 3≤m)) :
    leave r x L R z+leave r z R L x+32*max 0 (R-z-(x-L))≤74*m := by
  have := change a
  have := change (flip a)
  have := a.left
  have := a.right
  have := a.hp
  have := a.hw
  unfold loss at *
  omega

theorem deficit (a : Step r L x y z R p q w) (s : m=p+q+w-27) (b : 1≤m) :
    leave r x L R z+leave r z R L x+32*max 0 (R-z-(x-L))≤74*m+112 := by
  have := change a
  have := change (flip a)
  have := a.left
  have := a.right
  have := a.hp
  have := a.hw
  obtain ⟨g,_,_,_⟩ := sum_pair a
  obtain ⟨f1,f2,f3,f4⟩ := low a s b
  have := (minimum_cap a).2
  unfold loss at *
  omega

end E612.Center
