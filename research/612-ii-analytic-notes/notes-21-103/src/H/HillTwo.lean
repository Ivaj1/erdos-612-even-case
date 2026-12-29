import HillPaid
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Link Harbor
variable {a u : Harbor.Seq} {i k n : Nat}

theorem smallSum (s : Step r L x y z R p q w) (u : p+q+w≤27) :
    (q=14 → x+L≤13*r-67 ∧ 2*r+118≤cut r x L) ∧
    (q=15 → x+z≤12*(r-2)) ∧
    (16≤q → x+L≤11*r-21) ∧ (17≤q → x+L≤10*r-20) ∧
    (16≤q → r+110≤cut r x L ∨ (r=16 ∧ q=16 ∧ 144≤x ∧ x≤146 ∧ 158≤x+z)) := by
  obtain ⟨a,b,c⟩ := lowTotal s u
  have hr:=s.hr;have hp:=s.hp;have hw:=s.hw
  have hl:=s.hL;have hz:=s.hz;have hx:=s.hx
  have l:=s.left;have h:=s.first;have t:=s.triple
  have m : q*(x+z)≤(27-q)*(2*r*q-y) := by
    have f := s.last
    have v : 0≤2*r*q-y := by
      by_cases g : 2*r*q-y<0
      · have := Int.mul_pos hp (show 0<y-2*r*q by omega)
        have := Int.mul_pos s.hq hx;grind
      omega
    have := Int.mul_nonneg (show 0≤27-q-p-w by omega) v
    grind
  have g : 14*r≤q*r := Int.mul_le_mul_of_nonneg_right a (by omega)
  have j := s.right;have :=s.hR
  have f := Int.mul_nonneg (show 0≤26-q-p by omega)
    (show 0≤x+L+2*(q*r)-27*r+9-p-(26-q) by omega)
  have last : q*x≤(26-q)*(x+L+(2*q-27)*r+9-(26-q)) := by
    have := congrArg (fun n => p*n) t;have := congrArg (fun n => p*n) l;grind

  have upper : q=16 → x+z≤11*r-16 ∧ x≤10*r-14 := by
    intro jq;subst q;omega
  unfold cut
  rcases (show (q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25) by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | (by_cases h16 : r=16 <;> omega)


theorem firstHalf (s : Step r L x y z R p q w) (u : p+q+w=27)
    (fail : cut r x L<r+110) (q0 : q=15) :
    let G := 12*(r-2)-x-z
    0≤G ∧ G+w≤12 ∧ G+w+r≤28 ∧
      15*w*(r-2)-(w+3)*G≤15*z ∧ z≤w*(r-2) ∧ w≤7 := by
  subst q
  let G := 12*(r-2)-x-z
  have hr := s.hr;have hw:=s.hw;have hp:=s.hp
  have tr:=s.triple
  have b:=s.left
  have g : 0≤G := by have := (smallSum s (by omega)).2.1 rfl;unfold G;omega
  have c : 15*w*(r-2)-(w+3)*G≤15*z := by
    have := s.first
    have := congrArg (fun n => n*y) u
    have := congrArg (fun n => n*r) u
    have := congrArg (fun n => w*n) tr
    unfold G;grind
  have d : z≤w*(r-2) := by
    have := s.last
    have := Int.mul_nonneg (show 0≤w by omega) g
    have := congrArg (fun n => w*n) tr
    unfold G at *;grind
  have f : (3*r+45+2*w+2*G+L<r+110 ∨ 4*r+46+2*w+2*G<r+110) := by
    unfold cut at fail;unfold G;omega
  have j : w≤7 ∧ G+w≤12 ∧ G+w+r≤28 := by
    rcases f with f|f
    · rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 by omega)
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    omega
  exact ⟨g,j.2.1,j.2.2,c,d,j.1⟩

end E612.Hill
