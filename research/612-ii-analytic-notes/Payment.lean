import Sector
namespace E612.Sector
open Seams Drift Center
set_option maxHeartbeats 6000000
variable {r L x y z R p q w m : Int}

theorem stressed (a : Step r L x y z R p q w) (s : m=p+q+w-27) (hr : 71≤r)
    (e : exceptional q m w) (b : 1≤m) :
    due r x L R z≤370*m := by
  have pos := away a s hr e
  have hh : due r x L R z = fall r x L R z+fall r z R L x := by
    unfold due clip; omega
  rw [hh]
  have v1 := estimate a
  have v2 := estimate (flip a)
  have hw := a.hw
  have hp := a.hp
  have ht := a.triple
  have hu := a.last
  have ll := a.left
  have rr := a.right
  obtain ⟨f1,f2,f3,f4⟩ := low a s b
  by_cases g : q≤10
  · unfold exceptional at e; unfold top at v1 v2; omega
  have vv := (sum_pair a).2.2.2
  have hz' : q*z≤w*(x+z+(2*q-27)*r+9-q) := by
    have := congrArg (fun j => w*j) ht
    grind
  have zz : w=1 ∨ w=2 := by unfold exceptional at e; omega
  have small : (q=12 ∧ m=1 ∧ p+w=16) ∨ (q=11 ∧ m=2 ∧ p+w=18) := by
    unfold exceptional at e; omega
  have bend' : 5*bend r L-5*bend r z≤130*(p-q) := by
    have : q≤p := by omega
    unfold bend; omega
  have axis' : axis r x-axis r R≤370*m-130*(p-q) := by
    rcases small with ⟨i,_,j⟩|⟨i,_,j⟩ <;> subst q <;> rw [j] at vv <;>
      rcases zz with k|k <;> subst w <;> unfold axis <;> omega
  unfold top at v2
  unfold fall score at *
  omega

theorem localCharge (a : Step r L x y z R p q w) (s : m=p+q+w-27) (hr : 71≤r) :
    due r x L R z≤370*max 0 m := by
  have ll := a.left
  have rr := a.right
  have hp := a.hp
  have hw := a.hw
  by_cases b : m≤0
  · have i := leftward a (by omega)
    have j := leftward (flip a) (by omega)
    have := (minimum_cap a).1 (by omega)
    unfold due fall clip; omega
  have t : 1≤m := by omega
  rw [show max 0 m=m by omega]
  obtain ⟨f1,f2,f3,f4⟩ := low a s t
  have h := (minimum_cap a).2
  have g := (sum_pair a).1
  have v1 := estimate a
  have v2 := estimate (flip a)
  by_cases k : 370*m<top (q-w) (q-p)+top (q-p) (q-w)+160*max 0 (m-3*(q-9))
  · rcases arithmetic p q w m s hp hw g t f1 f2 f3 f4 (by omega) k with e|e
    · exact stressed a s hr e t
    · have z1 := stressed (flip a) (show m=w+q+p-27 by omega) hr e t
      unfold due clip at *; omega
  unfold due clip; omega
end E612.Sector
