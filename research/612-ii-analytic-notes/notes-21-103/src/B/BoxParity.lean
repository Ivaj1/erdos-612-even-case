import BoxFees
namespace E612.Seat
open Large Boxes
set_option maxHeartbeats 5400000
set_option linter.unusedVariables false
variable {r t p h j c u v w x y z : Int} {X Y Z A B : Pt} {n k : Nat}

open HalfCore
variable {m a b l f g : Int}

-- The excesses in the four positions are 2,16,16,2 after changing t=10 to t=11.
theorem oneSide (h : x+y=30*r) (e : Contact r (r+5) (x+r) (y+r) 2 16 16 m) :
    16*((r+6)/2)-r≤y := by
  unfold Contact at e; omega

theorem both (h : x+y=30*r)
    (e : Contact r (r+5) (x+r) (y+r) 2 16 16 m)
    (d : Contact r (x+r) (y+r) (r+5) 16 16 2 a) :
    16*((r+6)/2)-r≤x ∧ 16*((r+6)/2)-r≤y := by
  unfold Contact at e d;omega

theorem endsAfterShift (h : x+y=30*r)
    (e : Contact r (r+5) (x+r) (y+r) 2 16 16 m)
    (d : Contact r (x+r) (y+r) (r+5) 16 16 2 a)
    (l : f+14=x) (i : g+14=y) :
    16*((r+6)/2)-r-14≤f ∧ 16*((r+6)/2)-r-14≤g := by
  have := both h e d;omega

-- Both neighbours of the pair have excess one and thus zero slack.
theorem pin (h : x+y=30*r)
    (hp : 1≤5+10*l) (e : Contact (r+l) z (5+10*l) (x+10*l) u 1 15 m)
    (d : Contact (r+l) (y+10*l) (5+10*l) w 15 1 v a) :
    0≤l ∧ 26*l≤3*r-15 := by
  have h1 := e.2.2.2; have h2 := d.2.2.2
  have := d.1;have := d.2.1;have := e.1;have := e.2.1
  have := Int.le_max_right 0 (x+10*l-(2*(r+l)-m)*15)
  have := Int.le_max_right 0 (y+10*l-(2*(r+l)-a)*15)
  have := Int.le_max_left 0 (z-(2*(r+l)-m)*u)
  have := Int.le_max_left 0 (w-(2*(r+l)-a)*v)
  omega

theorem fixedRank (hr : r≤13) (h : x+y=30*r)
    (hp : 1≤5+10*l) (e : Contact (r+l) z (5+10*l) (x+10*l) u 1 15 m)
    (d : Contact (r+l) (y+10*l) (5+10*l) w 15 1 v a) :
    l=0 := by
  have := pin h hp e d;omega
end E612.Seat
