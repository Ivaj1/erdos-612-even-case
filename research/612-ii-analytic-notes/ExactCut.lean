import Wide
/-! Sharp integral cut for open gaps. No precomputed data. -/
namespace E612.Alternating
set_option maxHeartbeats 2700000
set_option linter.unusedVariables false
open scoped Classical
variable {r d t m x y z p q w F : Int}

def occupied (r x p : Int) := if r*p<x then p else 0
def localNet (r x y z p q w : Int) :=
  max 0 (x-r*p)+(y-r*q)+max 0 (z-r*w)
def Contact (r x y z p q w m : Int) :=
  (m-1)*q<y ∧ y≤m*q ∧ m≤2*r ∧
  y+max 0 (x-(2*r-m)*p)+max 0 (z-(2*r-m)*w)≤m*q

theorem side (cc : m≤r) (pos : 1≤x) :
    max 0 (x-r*p) + r*occupied r x p ≤ x ∧
    max 0 (x-r*p) ≤ max 0 (x-(2*r-m)*p)+(r-m)*occupied r x p := by
  unfold occupied
  split
  · rw [show max 0 (x-r*p)=x-r*p by omega]
    have : x-(2*r-m)*p≤max 0 (x-(2*r-m)*p) := by omega
    grind
  rw [show max 0 (x-r*p)=0 by omega,Int.mul_zero,Int.mul_zero]
  omega

theorem squeeze (hr : 2≤r) (hx : 1≤x) (hz : 1≤z) (hq : 1≤q)
    (low : y<r*q) (tri : x+y+z=d+q) (c : Contact r x y z p q w m) :
    m≤r ∧
    localNet r x y z p q w ≤ (r-m)*(occupied r x p+occupied r z w-q) ∧
    localNet r x y z p q w ≤ d+q-r*(occupied r x p+occupied r z w+q) := by
  obtain ⟨h,_,_,s⟩ := c
  have e : m≤r := by
    by_cases v : r≤m-1
    · have := Int.mul_nonneg (show 0≤m-1-r by omega) (show 0≤q by omega)
      grind
    omega
  obtain ⟨a,b⟩ := side (p:=p) e hx
  obtain ⟨a',b'⟩ := side (p:=w) e hz
  unfold localNet
  grind

theorem shortage (hr : 2≤r) (hx : 1≤x) (hz : 1≤z) (hq : 1≤q)
    (low : y<r*q) (tri : x+y+z=d+q) (c : Contact r x y z p q w m)
    (bad : 0<localNet r x y z p q w) :
    m<r ∧ q<occupied r x p+occupied r z w ∧ (2*r-1)*q+r<d ∧ y≤(r-1)*q := by
  obtain ⟨e,a,b⟩ := squeeze hr hx hz hq low tri c
  have n : m<r := by
    by_cases h : m=r
    · rw [h,Int.sub_self,Int.zero_mul] at a; omega
    omega
  have t : q<occupied r x p+occupied r z w := by
    by_cases u : occupied r x p+occupied r z w≤q
    · have := Int.mul_nonneg (show 0≤r-m by omega) (show 0≤q-(occupied r x p+occupied r z w) by omega)
      grind
    omega
  have := Int.mul_nonneg (show 0≤r by omega) (show 0≤occupied r x p+occupied r z w-q-1 by omega)
  have := Int.mul_nonneg (show 0≤r-1-m by omega) (show 0≤q by omega)
  have := c.2.1
  grind

theorem exactWide (hr : 2≤r) (hx : 1≤x) (hz : 1≤z) (hq : 1≤q)
    (low : y<r*q) (tri : x+y+z=d+q) (c : Contact r x y z p q w m)
    (limit : d≤(2*r-1)*(F+1)+r) (h : (r-1)*F<y) :
    localNet r x y z p q w ≤ 0 := by
  by_cases bad : 0<localNet r x y z p q w
  · obtain ⟨_,_,e,a⟩ := shortage hr hx hz hq low tri c bad
    by_cases u : q≤F
    · have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤F-q by omega)
      grind
    have := Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤q-(F+1) by omega)
    grind
  omega

theorem cutNine (hr : 16≤r) (hx : 1≤x) (hz : 1≤z) (hp : 1≤p) (hq : 1≤q)
    (low : y<r*q) (tri : x+y+z=27*r-9+q) (c : Contact r x y z p q w m)
    (xhigh : r*p<x) (cut : 13*r+p-26≤y) :
    localNet r x y z p q w ≤ 0 := by
  by_cases bad : 0<localNet r x y z p q w
  · obtain ⟨e,j,b,a⟩ := shortage (by omega : 2≤r) hx hz hq low tri c bad
    have v : q=13 := by
      by_cases u : q≤12
      · have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤12-q by omega)
        grind
      by_cases u : 14≤q
      · have := Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤q-14 by omega)
        grind
      omega
    subst q
    obtain ⟨_,f,k⟩ := squeeze (by omega : 2≤r) hx hz hq low tri c
    have lam : occupied r x p+occupied r z w=14 := by
      by_cases u : 15≤occupied r x p+occupied r z w
      · have := Int.mul_nonneg (show 0≤r by omega) (show 0≤occupied r x p+occupied r z w-15 by omega)
        grind
      omega
    have mm : m=r-1 := by have := c.2.1; omega
    rw [lam,mm] at f
    have P : occupied r x p=p ∨ occupied r x p=0 := by unfold occupied; split <;> omega
    have zhigh : r*w<z := by
      by_cases w' : z≤r*w
      · rw [show occupied r z w=0 from ite_eq_right (by omega)] at lam; omega
      omega
    rw [show occupied r z w=w from ite_eq_left zhigh] at lam
    have px : p≤13 := by omega
    rw [show occupied r x p=p from ite_eq_left xhigh] at lam
    unfold localNet at f
    have v1 := congrArg (fun l => r*l) lam
    change r*(p+w)=r*14 at v1
    rw [Int.mul_add] at v1
    omega
  omega
end E612.Alternating

