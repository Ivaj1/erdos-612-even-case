import TideRest
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}

def pass (r p q w : Int) : Prop :=
  (r-1)*max (p-w) (w-p)≤4*cost r p q w ∧
  max (13*p-11*q-2*w) (13*w-11*q-2*p)≤20*(p+q+w-27)

theorem reverse (a : pass r p q w) : pass r w q p := by
  unfold pass cost at *
  rw [Int.max_comm (w-p) (p-w)]
  grind

theorem take (s : Step r L x y z R p q w) (b : 28≤p+q+w) (j : pass r p q w) :
    0≤cost r p q w ∧ p-w≤10*(p+q+w-27) ∧
    (r-1)*(p-w)≤4*cost r p q w := by
  have hr := s.hr
  have q7 := (low s).1
  have g := Int.mul_le_mul_of_nonneg_left
    (show p-w≤max (p-w) (w-p) by omega) (show 0≤r-1 by omega)
  have z := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤max (p-w) (w-p) by omega)
  have c := j.1
  refine ⟨by omega,?_,by omega⟩
  by_cases m : p-w>10*(p+q+w-27)
  · have := Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤p-w-4*(p+q+w-27) by omega)
    unfold cost at c;grind
  omega

theorem budget (hr : 16≤r) (cp : 0≤c) (dp : (r-1)*(p-w)≤4*c)
    (de : max 0 i-max 0 j≤max 0 (10*(p-w))) :
    450*(r-1)*max 0 i-450*(r-1)*max 0 j≤18000*c := by
  have az := Int.mul_le_mul_of_nonneg_left de (show 0≤r-1 by omega)
  by_cases h : w≤p
  · rw [Int.max_eq_right (by omega : 0≤10*(p-w))] at az;grind
  rw [Int.max_eq_left (by omega : 10*(p-w)≤0)] at az;grind

theorem change (s : Step r L x y z R p q w) (b : 28≤p+q+w) (j : pass r p q w) :
    wedge r R z-wedge r x L≤18000*cost r p q w ∧
    (2544*(3*r-1)+6000)*((R-z)-(x-L))≤18000*cost r p q w := by
  have hr := s.hr;have hp := s.hp;have hw:=s.hw
  have h := s.left;have g:=s.right
  obtain ⟨cp,mv,dp⟩ := take s b j
  have l := j.2
  have q7 := low s
  let m := p+q+w-27
  have ct : cost r p q w = r*m+9-q := rfl
  have ea : max 0 (R-x)+max 0 (L-z)≤2*m := by unfold m;omega
  have fall : T r R z-T r x L≤6000*m := by
    have := slopes r L z;unfold T m;omega
  have mov : curve r R-curve r z-(curve r x-curve r L)≤6000*m := by
    have := lips r R x;have := lips r L z;unfold m at *;omega
  have tr : shade r R z-shade r x L≤6000*m := by
    have : 0≤m := by unfold m;omega
    unfold shade;omega
  have := Int.mul_le_mul_of_nonneg_left tr (show 0≤3*r-1 by omega)
  have d : R-z-(x-L)=m+27-3*q := by unfold m;omega
  have fc : face r R z-face r x L≤18000*cost r p q w := by unfold face;grind
  have de : max 0 (H r R z)-max 0 (H r x L)≤max 0 (10*(p-w)) := by unfold H;omega
  have re : reserve r R z-reserve r x L≤18000*cost r p q w := by
    exact budget hr cp dp de
  have ss : 2544*((R-z)-(x-L))≤6000*m := by unfold m at *;omega
  have := Int.mul_le_mul_of_nonneg_left ss (show 0≤3*r-1 by omega)
  unfold wedge;constructor
  · omega
  grind

theorem up (s : Step r L x y z R p q w) (b : 28≤p+q+w) (j : pass r p q w) :
    tent r R z-tent r x L≤18000*cost r p q w := by
  have t := change s b j
  have u := change (flip s) (by omega) (reverse j)
  rw [show cost r w q p=cost r p q w by unfold cost;grind] at u
  have := s.hr;have := (take s b j).1
  have e1 := Int.mul_sub (2544*(3*r-1)+6000) (R-z) (x-L)
  have e2 := Int.mul_sub (2544*(3*r-1)+6000) (L-x) (z-R)
  unfold tent
  split <;> split
  · omega
  · have := arms (r:=r) (A:=R) (B:=z) (by omega) (by omega)
    have := arms (r:=r) (A:=L) (B:=x) (by omega) (by omega);grind
  · have := arms (r:=r) (A:=x) (B:=L) (by omega) (by omega)
    have := arms (r:=r) (A:=z) (B:=R) (by omega) (by omega)
    omega
  · omega


theorem payment (s : Step r L x y z R p q w) (h : p+q+w≤27 ∨ pass r p q w) :
    tent r R z-tent r x L≤18000*cost r p q w := by
  by_cases u : p+q+w<27
  · exact red s u
  by_cases v : p+q+w=27
  · exact white s v
  exact up s (by omega) (h.resolve_left (by omega))
end E612.Tide
