import HillTwo
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Link Harbor
variable {a u : Harbor.Seq} {i k n : Nat}

variable {U V W I J K : Int}
theorem nearby (s : Step r L x y z R p q w) (u : p+q+w=27)
    (q0 : q=15 ∨ q=16) :
    5*z≤w*(5*r-7) := by
  have h := s.last
  have tr := s.triple
  have := s.hw
  have := s.left
  have :=s.hr
  have g := smallSum s (by omega)
  rcases q0 with rfl|rfl
  · have f := g.2.1 rfl
    have := Int.mul_le_mul_of_nonneg_right (show 2*r*15-y≤15*(r-2) by omega) (show 0≤w by omega)
    grind
  have := g.2.2.1 (by decide)
  have a : x+z≤11*r-16 := by
    have := s.first
    have j : 16*(x+z)≤11*(2*r*16-y) := by
      have := congrArg (fun n => n*y) (show p+w=11 by omega)
      have := congrArg (fun n => n*r) (show p+w=11 by omega);grind
    omega
  have := Int.mul_le_mul_of_nonneg_right (show 5*(2*r*16-y)≤16*(5*r-7) by omega)
    (show 0≤w by omega)
  grind

theorem after (s : Step r z R U V W I J K) (u : I+J+K=27) (hr : 16≤r)
    (sw : 1≤w) (cap : w≤7) (z0 : w*(r-2)-3≤z)
    (l : 15≤J) (h : J≤16) :
    w+1≤K ∧ J*R≤(26-J-w)*(R+z+(2*J-27)*r+9-(26-J-w)) := by
  have f := nearby s u (by omega)
  have b := s.left
  have a := s.hw
  have g : w+1≤K := by
    by_cases k : K≤w
    · have := Int.mul_le_mul_of_nonneg_right k (show 0≤5*r-12 by omega)
      grind
    omega
  refine ⟨g,?_⟩
  have := s.triple
  have := s.first
  have := s.hx;have :=s.hL;have :=s.hp
  have := Int.mul_le_mul_of_nonneg_right l (show 0≤r by omega)
  have := Int.mul_nonneg (show 0≤26-J-w-I by omega)
    (show 0≤R+z+2*(J*r)-27*r+9-I-(26-J-w) by omega)
  have := congrArg (fun n => I*n) s.triple
  have := congrArg (fun n => I*n) s.left
  grind

theorem both (s : Step r L x y z R p q w) (u : p+q+w=27)
    (s1 : Step r z R U V W I J K) (u1 : I+J+K=27) : r+110≤cut r x L := by
  by_cases f : cut r x L<r+110
  · have hr:=s.hr;have hw:=s.hw;have hp:=s.hp
    have b:=s.left;have c:=s.right
    have l:=(lowTotal s (by omega)).1
    have l1:=(lowTotal s1 (by omega)).1
    have t := smallSum s (by omega)
    have t1 := smallSum s1 (by omega)
    by_cases q0 : q=15
    · obtain ⟨a,g,k,e,d,j⟩:=firstHalf s u f q0
      have h : 15≤J ∧ J≤16 := by omega
      have y1 : w*(r-2)-3≤z := by
        rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 by omega) with
            rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      have z1 := (after s1 u1 hr hw j y1 h.1 h.2).2
      rcases (show J=15 ∨ J=16 by omega) with rfl|rfl <;>
        rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 by omega) with
            rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    obtain ⟨rfl,rfl,xa,xb,xz⟩ := (t.2.2.2.2 (by omega)).resolve_left (by omega)
    have h : 15≤J ∧ J≤16 := by omega
    have z1 := (after (w:=1) s1 u1 hr (by decide) (by decide) (by omega) h.1 h.2).2
    have := s.triple;have :=s.first
    have v : x+z≤160 := by
      have j := s.last
      have j : 16*(x+z)≤11*(2*16*16-y) := by
        have := congrArg (fun n => n*y) (show p+w=11 by omega);grind
      omega
    rcases (show J=15 ∨ J=16 by omega) with rfl|rfl <;> omega
  omega

end E612.Hill
