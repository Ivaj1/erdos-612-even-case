import PortageTent
namespace E612.Shore
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem exceptional (s : Step r L x y z R 12 9 1) :
    r≤2*z ∧ 39*r≤4*(R+z)+6 ∧ 39*r≤4*(x+L) ∧ bank r x L≤3*roof r x L := by
  have h := s.start;have f := s.finish;unfold lit at h f
  have := s.triple;have := s.hr;have := s.left;have := s.right
  have := s.first;have := s.last
  have a : direction r x L≤20*x+80*L+20*(r-1) := by unfold direction;omega
  unfold bank roof hood direction;omega

theorem special (s : Step r L x y z R 12 9 1) :
    bank r x L≤3*shade r x L := by
  have f := exceptional s
  have h := s.start;unfold lit at h
  have := s.triple;have := s.hr;have := s.left;have := s.right
  have := s.last
  have hi : bank r x L≤33000000*r := by unfold bank;omega
  have u : curve r L≤42000*r := by dsimp only [curve];omega
  have v : curve r x=78578*(r-1) := by dsimp only [curve];omega
  unfold shade lining fee;omega

theorem curveUp (s : Step r L x y z R p q w) (b : 22≤p+q+w)
    (n : ¬(p=12 ∧ q=9 ∧ w=1)) :
    lining r R z-lining r x L≤140000*(p+q+w-21) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have q0 := low s
  have h := s.left;have g := s.right
  have := lips r R x;have := lips r L z
  unfold lining fee
  by_cases t : w=12 ∧ q=9 ∧ p=1
  · rcases t with ⟨rfl,rfl,rfl⟩
    have := s.first;have := s.triple;have l := s.finish;unfold lit at l
    have := s.hx
    have := steep (A:=R) (show 1≤r by omega) (show r-1≤2*x by have := exceptional (flip s);omega)
    omega
  omega

theorem roofUp (s : Step r L x y z R p q w) (b : 22≤p+q+w)
    (n : ¬(p=12 ∧ q=9 ∧ w=1)) :
    roof r R z - roof r x L ≤157080000*(p+q+w-21) := by
  have hp := s.hp;have hw := s.hw
  have q0 := low s
  have h := s.left;have g := s.right
  have d : direction r x L-direction r R z≤320*(p+q+w-21) := by
    by_cases j : p=11 ∧ q=9 ∧ w=2
    · rcases j with ⟨rfl,rfl,rfl⟩
      have a := s.start;unfold lit at a
      have := s.hr;have := s.first;have := s.triple
      unfold direction;omega
    have f : 20*(q-w)-100*(q-p)≤320*(p+q+w-21) ∧
        26*(q-w)-73*(q-p)≤320*(p+q+w-21) ∧
        20*(q-w)-60*(q-p)≤320*(p+q+w-21) := by omega
    unfold direction;omega
  unfold roof hood;omega

theorem reserveUp (s : Step r L x y z R p q w) (b : 22≤p+q+w) :
    reserve r R z-reserve r x L≤471240000*cost r p q w := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have q0 := low s
  have h := s.left;have g := s.right
  let m := p+q+w-21
  have d : bank r R z-bank r x L≤471240000*m := by
    by_cases j : p=12 ∧ q=9 ∧ w=1
    · rcases j with ⟨rfl,rfl,rfl⟩
      have := exceptional s
      unfold m bank;omega
    have t : p-w≤10*m := by unfold m;omega
    unfold bank;omega
  have f : 147*(bank r R z-bank r x L)≤471240000*(150*m+7-q) := by
    by_cases j : q≤10
    · unfold m at *;omega
    have t : p-w≤9*m := by unfold m;omega
    have t1 : q≤19+m := by unfold m;omega
    unfold bank;omega
  have := Int.mul_nonneg (show 0≤r-150 by omega)
    (show 0≤471240000*m-(bank r R z-bank r x L) by omega)
  have eq : cost r p q w=r*m+7-q := rfl
  rw [eq];unfold reserve;grind

end E612.Shore
