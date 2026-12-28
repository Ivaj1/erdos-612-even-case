import ExactCut
/-! A general oriented cut, with two competing terms. The integer F
can be any upper bound on the central excess in a shortage, and
G can be any integer with 4t < 3(G+1). -/
namespace E612.Alternating
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
variable {r d t m x y z p q w F G S : Int}

theorem angular (hr : 2≤r) (hx : 1≤x) (hz : 1≤z) (hp : 1≤p) (hq : 1≤q)
    (low : y<r*q) (tri : x+y+z=d+q) (c : Contact r x y z p q w m)
    (xhigh : r*p<x) (hd : d=t*(3*r-1))
    (bound : d≤(2*r-1)*(F+1)+r) (small : F<t+r) (order : 4*t<3*(G+1))
    (cut : d+p-y=S) (fi : S≤d-(r-2)*F) (gi : S≤d-(r-1)*G) :
    localNet r x y z p q w ≤ 0 := by
  by_cases bad : 0<localNet r x y z p q w
  · obtain ⟨e,j,b,a⟩ := shortage hr hx hz hq low tri c bad
    have f : q≤F := by
      by_cases u : F+1≤q
      · have := Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤q-(F+1) by omega)
        grind
      omega
    have g : G<q := by
      by_cases u : q≤G
      · have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤G-q by omega)
        grind
      omega
    have active : (r-2)*q+p≤y := by
      have := Int.mul_nonneg (show 0≤r-2 by omega) (show 0≤F-q by omega)
      grind
    have mm : m=r-1 := by
      by_cases u : m≤r-2
      · have := Int.mul_nonneg (show 0≤r-2-m by omega) (show 0≤q by omega)
        have := c.2.1
        grind
      omega
    have px : p≤q := by grind
    have px' : occupied r x p=p := ite_eq_left xhigh
    rw [px'] at j
    have zw : r*w<z := by
      by_cases w' : z≤r*w
      · rw [show occupied r z w=0 from ite_eq_right (by omega)] at j; omega
      omega
    obtain ⟨_,up,mass⟩ := squeeze hr hx hz hq low tri c
    rw [px',show occupied r z w=w from ite_eq_left zw, mm] at up
    rw [px',show occupied r z w=w from ite_eq_left zw] at mass
    have lim : p+w+q≤3*t := by
      by_cases h : 3*t+1≤p+w+q
      · have := Int.mul_nonneg (show 0≤r by omega) (show 0≤p+w+q-(3*t+1) by omega)
        grind
      omega
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤3*t-(p+w+q) by omega)
    unfold localNet at up
    rw [show max 0 (x-r*p)=x-r*p by omega,show max 0 (z-r*w)=z-r*w by omega] at up
    grind
  omega

theorem oriented9 (hr : 8≤r) (hx : 1≤x) (hz : 1≤z) (hp : 1≤p) (hq : 1≤q)
    (low : y<r*q) (tri : x+y+z=27*r-9+q) (c : Contact r x y z p q w m)
    (hi : r*p<x) (cut : 27*r-9+p-y ≤ min (14*r+17) (15*r+3)) :
    localNet r x y z p q w ≤ 0 :=
  angular (t:=9) (F:=13) (G:=12) (S:=27*r-9+p-y) (by omega) hx hz hp hq low tri c hi
    (by omega) (by omega) (by omega) (by decide) rfl (by omega) (by omega)

theorem oriented10 (hr : 8≤r) (hx : 1≤x) (hz : 1≤z) (hp : 1≤p) (hq : 1≤q)
    (low : y<r*q) (tri : x+y+z=30*r-10+q) (c : Contact r x y z p q w m)
    (hi : r*p<x) (cut : 30*r-10+p-y ≤ min (16*r+18) (17*r+3)) :
    localNet r x y z p q w ≤ 0 :=
  angular (t:=10) (F:=14) (G:=13) (S:=30*r-10+p-y) (by omega) hx hz hp hq low tri c hi
    (by omega) (by omega) (by omega) (by decide) rfl (by omega) (by omega)

theorem oriented11 (hr : 8≤r) (hx : 1≤x) (hz : 1≤z) (hp : 1≤p) (hq : 1≤q)
    (low : y<r*q) (tri : x+y+z=33*r-11+q) (c : Contact r x y z p q w m)
    (hi : r*p<x) (cut : 33*r-11+p-y ≤ min (17*r+21) (19*r+3)) :
    localNet r x y z p q w ≤ 0 :=
  angular (t:=11) (F:=16) (G:=14) (S:=33*r-11+p-y) (by omega) hx hz hp hq low tri c hi
    (by omega) (by omega) (by omega) (by decide) rfl (by omega) (by omega)
end E612.Alternating
