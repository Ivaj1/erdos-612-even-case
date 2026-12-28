import Exteriors
/-! Modified transport for t = 9. All prices here are scaled by 20. -/
namespace E612.Sector
open Seams Drift Center
set_option maxHeartbeats 6000000
variable {r L x y z R p q w m : Int}

def axis (r A : Int) :=
  min (20*A) (min (10*A+105*r) (min (240*r-2*A) (264*r-4*A)))
def score (r A B : Int) := axis r A+5*bend r B
def fall (r A B C H : Int) := max 0 (score r A B-score r C H)
def clip (r D : Int) := max (-7*r) (min (7*r) D)
def due (r A B C H : Int) := fall r A B C H+fall r H C B A+
  160*max 0 (clip r (C-H)-clip r (A-B))
def top (a b : Int) := max 0 (max (20*a) (-4*a)-min (40*b) (130*b))

theorem leftward (a : Step r L x y z R p q w) (s : p+q+w≤27) :
    score r x L≤score r R z := by
  have := advance a s
  have := (minimum_cap a).1 s
  have := a.right
  have := a.hp
  unfold score axis
  unfold J at *
  omega

theorem estimate (a : Step r L x y z R p q w) :
    fall r x L R z ≤ top (q-w) (q-p) := by
  have := a.left
  have := a.right
  have i : axis r x-axis r R≤max (20*(q-w)) (-4*(q-w)) := by
    unfold axis; omega
  have j : 5*bend r L-5*bend r z ≤ -min (40*(q-p)) (130*(q-p)) := by
    unfold bend; omega
  unfold fall score top
  omega

theorem arithmetic (p q w m : Int) (s : m=p+q+w-27) (hp : 1≤p) (hw : 1≤w)
    (g : 7≤q) (b : 1≤m)
    (f1 : q=7 → 79≤m) (f2 : q=8 → 19≤m) (f3 : q=9 → 8≤m)
    (f4 : q=10 → 4≤m) (f5 : m=1 → 12≤q)
    (k : 370*m<top (q-w) (q-p)+top (q-p) (q-w)+160*max 0 (m-3*(q-9))) :
    exceptional q m w ∨ exceptional q m p := by
  have z : 1≤min p w := by omega
  have l : q≤12 := by unfold top at k; omega
  have u : 74*m<26*m+702-48*q-30*min p w+32*max 0 (m-3*(q-9)) := by
    unfold top at k; omega
  have v := arith q m (min p w) g l z b f1 f2 f3 f4 f5 u
  by_cases t : p≤w
  · rw [show min p w=p by omega] at v; exact .inr v
  rw [show min p w=w by omega] at v; exact .inl v

theorem away (a : Step r L x y z R p q w) (s : m=p+q+w-27) (hr : 71≤r)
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
end E612.Sector
