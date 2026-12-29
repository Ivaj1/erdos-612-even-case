import MesaTent
namespace E612.Mesa
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem exceptional (s : Step r L x y z R 12 9 1) :
    z<R ∧ 39*r≤4*(R+z)+6 ∧ 39*r≤4*(x+L) ∧ bank r x L≤3*roof r x L+471240000 ∧ 3*r≤x-L := by
  have h := s.start;have f := s.finish;unfold lit at h f
  have := s.triple;have := s.hr;have := s.left;have := s.right
  have := s.first;have := s.last
  have a : direction r x L≤20*x+80*L+20*(r-1) := by unfold direction;omega
  unfold bank roof hood direction;omega

theorem special (s : Step r L x y z R 12 9 1) :
    bank r x L≤3*shade r x L+471240000 ∧ 3*r≤x-L := by
  have f := exceptional s
  have h := s.start;unfold lit at h
  have := s.triple;have := s.hr;have := s.left;have := s.right
  have := s.last
  have := s.hL
  have hi : bank r x L≤42000000*r := by unfold bank;omega
  have u : curve r L≤46000*r := by dsimp only [curve];omega
  have v : curve r x=78578*(r-1) := by dsimp only [curve];omega
  unfold shade lining fee;omega

theorem eight (s : Step r L x y z R p 8 w) (a : p+w=15) (i : 13≤p) :
    r-1≤2*z ∧ z≤R := by
  have t:=s.start;have v:=s.finish;unfold lit at t v
  have :=s.triple;have :=s.first;have :=s.last;have :=s.hr
  have :=s.left;have :=s.right;have :=s.hw
  rcases (show p=13 ∨ p=14 by omega) with rfl|rfl <;>
    rcases (show w=1 ∨ w=2 by omega) with rfl|rfl <;> omega

theorem curveUp (s : Step r L x y z R p q w) (b : 22≤p+q+w)
    (n : ¬(p=12 ∧ q=9 ∧ w=1)) (axis : L≤x) :
    lining r R z-lining r x L≤140000*(p+q+w-21) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have q0 := low s
  have h := s.left;have g := s.right
  have := lips r R x;have := lips r L z
  unfold lining fee
  by_cases j : q=8 ∧ p+w=15
  · rcases j with ⟨rfl,j⟩
    by_cases v : 13≤p
    · have := steep (A:=L) (by omega) (eight s j v).1
      omega
    by_cases v : 13≤w
    · have := steep (A:=R) (by omega) (eight (flip s) (by omega) v).1
      omega
    omega
  by_cases t : w=12 ∧ q=9 ∧ p=1
  · rcases t with ⟨rfl,rfl,rfl⟩
    have := s.first;have := s.triple;have l := s.finish;unfold lit at l
    have := s.hx
    have := exceptional (flip s)
    omega
  omega

theorem roofUp (s : Step r L x y z R p q w) (b : 22≤p+q+w)
    (n : ¬(p=12 ∧ q=9 ∧ w=1)) :
    roof r R z - roof r x L ≤157080000*(p+q+w-21) := by
  have hp := s.hp;have hw := s.hw
  have q0 := low s
  have h := s.left;have g := s.right
  have d : direction r x L-direction r R z≤320*(p+q+w-21) := by
    by_cases j : p=14 ∧ q=8 ∧ w=1
    · rcases j with ⟨rfl,rfl,rfl⟩
      have t:=s.start;have v:=s.finish;unfold lit at t v
      have :=s.triple;have :=s.first;have :=s.last;have :=s.hr
      unfold direction;omega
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

theorem wallUp (s : Step r L x y z R p q w) (b : 22≤p+q+w) :
    wall r R z-wall r x L≤471240000*cost r p q w := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have q0 := low s
  have h := s.left;have g := s.right
  let m := p+q+w-21
  by_cases k : p=12 ∧ q=9 ∧ w=1 ∧ r<70
  · rcases k with ⟨rfl,rfl,rfl,e⟩
    have :=exceptional s
    have l : bank r R z-bank r x L≤475524000 := by unfold bank;omega
    have := Int.mul_nonneg (show 0≤r-3 by omega) (show 0≤475524000-(bank r R z-bank r x L) by omega)
    unfold wall cost;grind
  have d : bank r R z-bank r x L≤471240000*m := by
    by_cases j : p=12 ∧ q=9 ∧ w=1
    · rcases j with ⟨rfl,rfl,rfl⟩
      have := exceptional s
      unfold m bank;omega
    have t : p-w≤10*m := by unfold m;omega
    unfold bank;omega
  have f : 62*(bank r R z-bank r x L)≤471240000*(65*m+7-q) := by
    by_cases j : q≤10
    · unfold m at *;omega
    have t : p-w≤9*m := by unfold m;omega
    have t1 : q≤19+m := by unfold m;omega
    unfold bank;omega
  have := Int.mul_nonneg (show 0≤r-65 by omega)
    (show 0≤471240000*m-(bank r R z-bank r x L) by omega)
  have eq : cost r p q w=r*m+7-q := rfl
  rw [eq];unfold wall;grind

theorem boostStep (s : Step r L x y z R p q w) (b : 22≤p+q+w) :
    boost r R z-boost r x L≤157080000*(p+q+w-21) := by
  have :=s.hr;have :=s.hp;have :=s.hw;have :=s.left;have :=s.right
  have :=s.triple;have :=s.first;have :=s.hL
  have :=low s
  unfold boost
  by_cases v : p=11 ∧ q=10 ∧ w=1
  · rcases v with ⟨rfl,rfl,rfl⟩;omega
  by_cases v : p=12 ∧ q=9 ∧ w=1
  · rcases v with ⟨rfl,rfl,rfl⟩;omega
  by_cases v : p=11 ∧ q=9 ∧ w=2
  · rcases v with ⟨rfl,rfl,rfl⟩;omega
  omega

theorem reserveUp (s : Step r L x y z R p q w) (b : 22≤p+q+w) :
    reserve r R z-reserve r x L≤471240000*cost r p q w := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have h := s.left;have g := s.right
  let m := p+q+w-21
  have z1 : 0≤cost r p q w := by
    have := Int.mul_le_mul_of_nonneg_right hr (show 0≤p+q+w-21 by omega)
    unfold cost;omega
  have v := Int.mul_le_mul_of_nonneg_left
    (boostStep s b)
    (show 0≤3*r-1 by omega)
  have eq : cost r p q w=r*m+7-q := rfl
  have du := congrArg (fun n => 157080000*n) (show R-z-(x-L)=m+21-3*q by unfold m;omega)
  have z2 : wing r R z-wing r x L≤471240000*cost r p q w := by
    unfold wing;grind
  have := wallUp s b
  unfold reserve;omega

end E612.Mesa
