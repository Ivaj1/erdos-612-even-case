import DockRed
namespace E612.Dock
set_option maxHeartbeats 3900000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem charge (s : Step r L x y z R p q w) (hr : 6≤r) (b : 19≤p+q+w)
    (c : 0≤cost r p q w) :
    reserve r R z-reserve r x L≤1837836000*cost r p q w := by
  have h := s.left;have g := s.right
  have hp := s.hp;have hw := s.hw;have := low s;have hrr := s.hr
  by_cases exc : p=10 ∧ q=8 ∧ w=1
  · rcases exc with ⟨rfl,rfl,rfl⟩
    have := s.start;have := s.finish;unfold lit at *
    have := s.triple;have := s.first;have := s.last
    unfold reserve room capital base tilt cost
    rcases (show r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind
  let m:=p+q+w-18
  have l : p-w≤8*m := by unfold m;omega
  have v : 229729500*3*(p-w)+tilt r*(p-q)≤1837836000*(6*m+6-q) := by
    unfold tilt m; split <;> omega
  have f := Int.mul_nonneg (show 0≤r-6 by omega) (show 0≤8*m-p+w by omega)
  have d : cost r p q w=r*m+6-q := rfl
  have u : room r R z-room r x L≤1837836000*cost r p q w := by
    unfold room
    have := congrArg (fun j : Int => tilt r*j) h
    have := congrArg (fun j : Int => r*j) h
    have := congrArg (fun j : Int => r*j) g
    grind
  unfold reserve;omega

theorem comp (s : Step r L x y z R p q w) (b : 19≤p+q+w) (hr0 : 6≤r) (c0 : 0≤cost r p q w) :
    0≤1837836000*cost r p q w ∧
    (232792560*(3*r-1)+612612000)*((R-z)-(x-L))≤1837836000*cost r p q w ∧
    face r R z-face r x L≤1837836000*cost r p q w ∧
    reserve r R z-reserve r x L≤1837836000*cost r p q w := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have q0 := low s
  have h := s.left;have g := s.right
  let m := p+q+w-18
  have t : 1≤m := by unfold m;omega
  have a : 2*(max 0 (R-x)+max 0 (L-z))≤5*m ∧
      q-w-3*(q-p)≤13*m ∧ max 0 (p-w)≤9*m := by
    unfold m;omega
  have j : shade r R z-shade r x L≤612612000*m := by
    have := lips r R x;have := lips r L z
    have e : max 0 (plane r R z)-max 0 (plane r x L)≤612612000*m := by
      by_cases c : p=10 ∧ q=8 ∧ w=1
      · rcases c with ⟨rfl,rfl,rfl⟩
        have := s.triple;have := s.first;have := s.last;unfold m plane;omega
      unfold m plane;omega
    unfold shade;omega
  have := Int.mul_le_mul_of_nonneg_left j (show 0≤3*r-1 by omega)
  have := Int.mul_le_mul_of_nonneg_left
    (show 232792560*((R-z)-(x-L))≤612612000*m by omega) (show 0≤3*r-1 by omega)
  have dd : (R-z)-(x-L)=m+18-3*q := by unfold m;omega
  have := charge s hr0 b c0
  have eq : cost r p q w=r*m+6-q := rfl
  rw [eq];unfold face
  grind

theorem up (s : Step r L x y z R p q w) (b : 19≤p+q+w) (hr0 : 6≤r) (c0 : 0≤cost r p q w) :
    tent r R z-tent r x L≤1837836000*cost r p q w := by
  have t := comp s b hr0 c0
  have u := comp (flip s) (by omega) hr0 (by rw [show cost r w q p=cost r p q w by unfold cost;grind];exact c0)
  rw [show cost r w q p=cost r p q w by unfold cost;grind] at u
  have := s.hr
  have e1 := Int.mul_sub (232792560*(3*r-1)+612612000) (R-z) (x-L)
  have e2 := Int.mul_sub (232792560*(3*r-1)+612612000) (L-x) (z-R)
  unfold tent
  split <;> split
  · unfold wedge;omega
  · have := arms (r:=r) (A:=R) (B:=z) (by omega) (by omega)
    have := arms (r:=r) (A:=L) (B:=x) (by omega) (by omega);grind
  · have := arms (r:=r) (A:=x) (B:=L) (by omega) (by omega)
    have := arms (r:=r) (A:=z) (B:=R) (by omega) (by omega)
    omega
  · unfold wedge;omega

end E612.Dock
