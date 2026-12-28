import Core
namespace E612.Center
open Seams Drift
set_option maxHeartbeats 7000000
variable {r L x y z R p q w m : Int}

def exceptional (q m w : Int) :=
  (q=12 ∧ m=1 ∧ w≤2) ∨ (q=11 ∧ m=2 ∧ w≤2) ∨
  (q=10 ∧ m≤5 ∧ w≤2) ∨ (q=9 ∧ m≤14 ∧ w≤4) ∨ (q=8 ∧ m≤23 ∧ w≤3)

def leakage (r A B C H m : Int) :=
  max 0 (leave r A B C H+leave r H C B A+32*max 0 (C-H-(A-B))-74*max 0 m)


theorem algebra (a b : Int) :
  loss a b+loss b a≤max (22*max 0 (-a-b)) (max (4*max a b) (4*max a b-26*min a b)) := by
  unfold loss; omega

theorem arith (q m j : Int) (l : 7≤q) (h : q≤12) (z : 1≤j) (g : 1≤m)
    (f1 : q=7 → 79≤m) (f2 : q=8 → 19≤m) (f3 : q=9 → 8≤m) (f4 : q=10 → 4≤m)
    (f5 : m=1 → 12≤q)
    (v : 74*m<26*m+702-48*q-30*j+32*max 0 (m-3*(q-9))) : exceptional q m j := by
  have k : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 := by omega
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold exceptional <;> omega

theorem identify (a : Step r L x y z R p q w) (s : m=p+q+w-27)
    (j : 0<leakage r x L R z m) :
    exceptional q m w ∨ exceptional q m p := by
  have hl := a.left
  have hd := a.right
  have hp := a.hp
  have hw := a.hw
  by_cases u : m≤0
  · have t := advance a (by omega)
    have t' := advance (flip a) (by omega)
    have := (minimum_cap a).1 (by omega)
    unfold leakage leave at j; omega
  by_cases l : 13≤q
  · have v := thirteen a s (by omega) (by omega)
    unfold leakage at j; omega
  obtain ⟨g,_,_,_⟩ := sum_pair a
  obtain ⟨f1,f2,f3,f4⟩ := low a s (by omega)
  have h := (minimum_cap a).2
  have c : 74*m<26*m+702-48*q-30*min p w+32*max 0 (m-3*(q-9)) := by
    have b := algebra (q-w) (q-p)
    have c := change a
    have d := change (flip a)
    rw [show max (q-w) (q-p)=q-min p w by omega,
        show min (q-w) (q-p)=q-(p+w-min p w) by omega] at b
    have s1 : 54*max 0 (m-3*(q-9))≤74*m := by omega
    have s2 : 4*(q-min p w)+32*max 0 (m-3*(q-9))≤74*m := by omega
    unfold leakage at j
    omega
  have v := arith q m (min p w) g (by omega) (by omega) (by omega) f1 f2 f3 f4 (by omega) c
  by_cases t : p≤w
  · rw [show min p w=p by omega] at v; exact .inr v
  rw [show min p w=w by omega] at v; exact .inl v

theorem far (a : Step r L x y z R p q w) (s : m=p+q+w-27) (hr : 500≤r)
    (f : exceptional q m w) :
    12*r<x+L ∧ 12*r<R+z ∧ 9*r-12≤x-L ∧ 9*r-12≤R-z := by
  have := a.left
  have := a.right
  have := a.hp
  have := a.hw
  have ht := a.triple
  have hz := a.last
  obtain ⟨g,_,k,v⟩ := sum_pair a
  have hz' : q*z≤w*(x+z+(2*q-27)*r+9-q) := by
    have := congrArg (fun j => w*j) ht
    grind
  have use (n j : Int) (t : p+w≤n) (l : w≤j) :
      q*(x+z)≤n*(x+z+(2*q-27)*r+9-q) ∧ q*z≤j*(x+z+(2*q-27)*r+9-q) := by
    have := nn (show 0≤n-(p+w) by omega) k
    have := nn (show 0≤j-w by omega) k
    grind
  rcases f with ⟨h,m1,t⟩|⟨h,m1,t⟩|⟨h,m1,t⟩|⟨h,m1,t⟩|⟨h,m1,t⟩
  · subst q; have := use 16 2 (by omega) t; omega
  · subst q; have := use 18 2 (by omega) t; omega
  · subst q; have := use 22 2 (by omega) t; omega
  · subst q; have := use 32 4 (by omega) t; omega
  · subst q; have := use 42 3 (by omega) t; omega
end E612.Center
