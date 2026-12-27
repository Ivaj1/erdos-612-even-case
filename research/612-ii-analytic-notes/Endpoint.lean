import Std

/-!
T=9. A uniform bound for a single lit end. Independent of the v29 build.
All lower-case Greek letters, X,Y and gaps in the rational lemmas are
normalized by rank. B is the gap at the last vertex and h = -gap_y.
The price J is boundary / r^2. See the accompanying note.
-/
namespace E612.Endpoint
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false

theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have := Rat.mul_nonneg (show 0≤-x by grind) (show 0≤-x by grind)
  grind

abbrev nn {x y : Rat} := @Rat.mul_nonneg x y

-- A purely integral dichotomy. The last exceptional unit of gap
-- cannot be paired with an excess w<14 and a strictly negative B.
theorem contact (r q y z w : Int) (hr : 16≤r) (hw : 1≤w) (hq : 14≤q)
    (hy : 13*r+w+1≤y) (hY : y≤r*q) (hz : z≤14*r-10)
    (pair : q*z+w*y≤2*r*q*w) :
    z≤r*w ∨ r*q+y-(27*r-9)≥2*w ∨ y=r*q ∨
    (q=14 ∧ w≤13 ∧ y≤14*r-2) := by
  by_cases h : z≤r*w
  · grind
  have w13 : w≤13 := by
    by_cases k : 14≤w
    · have := Int.mul_le_mul_of_nonneg_left k (show 0≤r by omega)
      omega
    omega
  by_cases hl : q≥15
  · have := Int.mul_le_mul_of_nonneg_left hl (show 0≤r by omega)
    omega
  have qq : q=14 := by omega
  subst q
  by_cases u : y=14*r-1
  · subst y
    grind
  grind

-- Exact decomposition of the endpoint cost after normalization.
def price (p q w X g h B v e : Rat) : Rat :=
  p*g*g/2+(X+v)*(g-h)+(3*q/2+2*w)*h*h-2*(v-w*e)*h+2*w*(1+e+h)*(B-h)

theorem identity (p q w X Z g h B v e : Rat) (hz : Z=w*(1-B)) :
    (p*g*g+q*h*h+2*(X+v)*(g-h))/2 + (q*h*h-2*(v+Z)*h) + 2*(1+e)*w*B =
    price p q w X g h B v e := by
  subst Z
  unfold price
  grind

theorem cross (X v g h : Rat) (ha : 0≤X+v) (hg : h≤g) :
    0≤(X+v)*(g-h) := nn ha (by grind)

theorem tail (w h B e : Rat) (hw : 1≤w) (he : 0≤e) (hh : -1≤h) (hb : h≤B) :
    2*w*e*(B-h)≤2*w*(1+e+h)*(B-h) ∧ 0≤2*w*e*(B-h) := by
  have a : 0≤2*w := by grind
  have b : 0≤B-h := by grind
  have := nn (nn a (show 0≤1+h by grind)) b
  have := nn (nn a he) b
  grind

theorem low (p q w X Y g h B v e : Rat) (hw : 1≤w) (he : 0≤e) (hq : 14≤q)
    (hY : 13+(w+1)*e≤Y) (hy : Y=q*(1+h)) (hv : v=Y-27/2+9*e/2)
    (hh : -1≤h) (hb : h≤B) (hl : h≤0)
    (hc : 0≤B ∨ 2*w*e≤q+Y-27+9*e ∨ h=0 ∨ (q=14 ∧ w≤13 ∧ q*h≤-2*e)) :
    p*g*g/2 + q*h*h/2 + (X+v)*(g-h) ≤ price p q w X g h B v e := by
  obtain ⟨a,b⟩ := tail w h B e hw he hh hb
  have y0 := nn (show 0≤w by grind) he
  have y1 : 0≤q+Y-27+9*e := by grind
  have y2 := nn y1 (show 0≤-h by grind)
  have y3 := nn (show 0≤w by grind) (sq h)
  have y4 := congrArg (fun u => u*h) hy
  have y5 := congrArg (fun u => u*h) hv
  unfold price
  rcases hc with hc|hc|hc|hc
  · have := nn y0 hc
    grind
  · have := nn (show 0≤q+Y-27+9*e-2*w*e by grind) (show 0≤-h by grind)
    grind
  · subst h
    grind
  · obtain ⟨qq,wu,hu⟩ := hc
    subst q
    have := nn (show 0≤13-w by grind) he
    have := nn (show 0≤w by grind) (show 0≤-2*e-14*h by grind)
    have ht : 0≤14+Y-27+9*e-2*w*e-2*w*h := by grind
    have := nn ht (show 0≤-h by grind)
    grind

-- Two estimates when the middle gap is nonnegative.
theorem lowWide (p X g h v : Rat) (hp : 17≤p) (hx : 0≤X)
    (hX : X≤14+p/16) (hg : p*g=p-X) (hh : h≤0) (hv : -1/2≤v)
    (ha : 0≤X+v) : 17*(p-16)/48≤ p*g*g/2+(X+v)*(g-h) := by
  have gn : 0≤g := Rat.le_of_mul_le_mul_left (c:=p) (by grind) (by grind)
  have := nn gn hx
  have := nn (show 0≤v+1/2 by grind) gn
  have := nn ha (show 0≤-h by grind)
  have := nn (show 0≤p-17 by grind) gn
  have := congrArg (fun u => u*g) hg
  grind

theorem lowBoth (p q X Y g h : Rat) (hp : 0≤p) (hq : 0≤q)
    (hs : 32≤p+q) (hu : X+Y≤27+(p+q-10)/16) (hg : p*g=p-X) (hh : q*h=Y-q) :
    17*(p+q-32)/96≤p*g*g/2+q*h*h/2 := by
  have := nn hp (sq (9*g-2))
  have := nn hq (sq (9*h+2))
  grind

-- A high cap with strictly negative middle gap forces p≥q≥14.
theorem high (p q w X Y g h B v e : Rat) (hp : 14≤p) (hq : 14≤q)
    (hw : 1≤w) (he : 0≤e) (he' : 16*e≤1) (hx : 0≤X) (hX : X≤53/4)
    (hg : p*g=p-X) (hy : Y=q*(1+h)) (hv : v=Y-27/2+9*e/2)
    (hh : 0≤h) (hb : h≤B) (hG : h≤g) (hd : v≤p*e)
    (hu : X+2*v≤Y+q*e) :
    0≤ price p q w X g h B v e ∧
    17*(p-16)/48 ≤ price p q w X g h B v e := by
  have qp := nn (show 0≤q by grind) hh
  have vt : 0≤v := by grind
  have a := nn vt (show 0≤g-h by grind)
  have b := nn hx (show 0≤g by grind)
  have c := nn (nn (show 0≤w by grind) he) hh
  have hh2 := nn (show 0≤q by grind) (sq h)
  have wh2 := nn (show 0≤w by grind) (sq h)
  have tv := tail w h B e hw he (by grind) hb
  have hx1 := congrArg (fun u => u*g) hg
  have hx2 := congrArg (fun u => u*h) hy
  have hx3 := nn (show 0≤Y+q*e-(X+2*v) by grind) hh
  have hx4 := nn (show 0≤1-16*e by grind) qp
  have hx5 := nn (show 0≤1-16*e by grind) (show 0≤p-9/2 by grind)
  have hx6 : q*h≤ (p-25/2)/16 := by grind
  unfold price
  grind

theorem smallNonneg (p q w X g h B v e : Rat)
    (hp : 1≤p) (hw : 1≤w) (he : 0≤e)
    (hh : 0≤h) (hb : h≤B) (hG : h≤g) (ha : 0≤X+v)
    (hk : v≤q*h) (hwq : q≤p+w) :
    0≤price p q w X g h B v e := by
  have := tail w h B e hw he (by grind) hb
  have := cross X v g h ha hG
  have := nn (show 0≤p by grind) (nn (show 0≤g+h by grind) (show 0≤g-h by grind))
  have := nn (show 0≤p+4*w-q by grind) (sq h)
  have := nn (show 0≤q*h-v by grind) hh
  have := nn (nn (show 0≤w by grind) he) hh
  unfold price
  grind

def core (q X g h v : Rat) : Rat :=
  17/3-6*X/13+17*(g-6/13)*(g-6/13)/2+(X+v)*(g-h)+(3*q/2+2)*h*h-2*v*h

theorem smallLeft (q X g h v : Rat) (hq : 7≤q) (ht : q≤13)
    (hX : X≤9) (hh : 0≤h) (hu : h≤1) (hG : h≤g)
    (hv : v≤q*h+q-13) (ha : 0≤X+v) (hs : X+v≤14) :
    0≤core q X g h v := by
  have a := sq (g-6/13)
  have b := cross X v g h ha hG
  have k : v≤q*h := by grind
  have c := nn (show 0≤13-q by grind) (sq h)
  have d := nn (show 0≤q*h-v by grind) hh
  unfold core
  by_cases kl : h≤1/2
  · have := nn (show 0≤1/2-h by grind) (show 0≤1/2+h by grind)
    grind
  by_cases qr : q≤23/2
  · have := nn (show 0≤23/2-q by grind) (sq h)
    have := nn (show 0≤q*h-v-3/2 by grind) hh
    have := nn (show 0≤1-h by grind) hh
    grind
  have := nn (show 0≤h-1/2 by grind) (show 0≤1-h by grind)
  have := nn (show 0≤q-23/2 by grind) hh
  have := nn (show 0≤2*h-6/13 by grind) (show 0≤q*h-v by grind)
  grind

theorem smallRight (q X g h v : Rat) (hq : 7≤q) (ht : q≤13)
    (hX : 9≤X) (hh : 0≤h) (hG : h≤g) (hv : -1/2≤v)
    (hk : v≤q*h) (hs : X+v≤14) :
    0≤core q X g h v := by
  have a := nn (show 0≤17*(g+h-12/13)/2+X+v by grind) (show 0≤g-h by grind)
  unfold core
  by_cases kl : h≤3/13
  · have := nn (show 0≤v+1/2 by grind) (show 0≤6/13-2*h by grind)
    have := nn (show 0≤q-7 by grind) (sq h)
    have := sq (546*h-89)
    grind
  have := nn (show 0≤2*h-6/13 by grind) (show 0≤q*h-v by grind)
  have := nn (show 0≤17-q by grind) (sq (13*h-6))
  have := nn (show 0≤h-3/13 by grind) (show 0≤h+3/13 by grind)
  grind

theorem smallWide (p q w X g h B v e : Rat) (hp : 17≤p) (hq : 7≤q) (ht : q≤13)
    (hw : 1≤w) (he : 0≤e) (hg : p*g=p-X)
    (hh : 0≤h) (hu : h≤1) (hb : h≤B) (hG : h≤g)
    (hv : -1/2≤v) (hk : v≤q*h+q-13) (ha : 0≤X+v) (hs : X+v≤14) :
    17*(p-16)/48≤price p q w X g h B v e := by
  have a : 0≤core q X g h v := by
    by_cases l : X≤9
    · exact smallLeft q X g h v hq ht l hh hu hG hk ha hs
    exact smallRight q X g h v hq ht (by grind) hh hG hv (by grind) hs
  unfold core at a
  have := nn (show 0≤p-17 by grind) (sq (13*g-6))
  have := nn (show 0≤w-1 by grind) (sq h)
  have := nn (nn (show 0≤w by grind) he) hh
  have := tail w h B e hw he (by grind) hb
  unfold price
  grind

-- Discrete facts used in the rational estimates.
structure Window (r L x y z R p q w : Int) : Prop where
  hr : 16≤r
  hL : 1≤L
  hR : 1≤R
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  triple : x+y+z=27*r-9+q
  left : L+q=z+p
  right : R+q=x+w
  first : q*x+p*y≤2*r*p*q
  last : q*z+w*y≤2*r*q*w
  mark : R+z+9<14*r ∧ 2*R+z<27*r-9 ∧ R+2*z<27*r-9
  stop : ¬(x+L+9<14*r ∧ 2*x+L<27*r-9 ∧ x+2*L<27*r-9)

variable {r L x y z R p q w : Int}

theorem geometry (a : Window r L x y z R p q w) :
    13*r+w+1≤y ∧ 2*y≤27*r-9+2*p ∧ 27*r-9≤2*(x+y) ∧
    z≤14*r-10 ∧ x≤14*r+q-11 ∧
    (2*(14*r-9-R-z)≤2*p-2 ∨ 27*r-9-2*R-z≤p+q-2 ∨ 27*r-9-R-2*z≤2*p-2) := by
  rcases a with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  omega

theorem caps (a : Window r L x y z R p q w) :
    7≤q ∧ y≤2*r*q ∧ (q≤13 → q≤p+w) ∧
    (14≤q → r*q<y → q≤p ∧ 4*x≤53*r) := by
  obtain ⟨ha,hb,_,_,_,_⟩ := geometry a
  rcases a with ⟨hr,_,_,hx,hy,hz,hp,hq,hw,ht,_,_,uu,vv,_,_⟩
  have u := Int.mul_pos (show 0<q by omega) (show 0<x by omega)
  have v : y≤2*r*q := by
    by_cases k : 2*r*q<y
    · have := Int.mul_pos (show 0<p by omega) (show 0<y-2*r*q by omega)
      grind
    omega
  have qm : 7≤q := by
    by_cases k : q≤6
    · have := Int.mul_le_mul_of_nonneg_left k (show 0≤2*r by omega)
      omega
    omega
  refine ⟨qm,v,?_,?_⟩
  · intro k
    have h : 2*r*q-y<x+z := by
      have := Int.mul_le_mul_of_nonneg_left k (show 0≤2*r by omega)
      grind
    by_cases zq : q≤p+w
    · exact zq
    have := Int.mul_pos (show 0<q by omega) (show 0<x+z-(2*r*q-y) by omega)
    have := Int.mul_nonneg (show 0≤q-p-w by omega) (show 0≤2*r*q-y by omega)
    grind
  · intro k m
    have := Int.mul_nonneg (show 0≤q-14 by omega) (show 0≤r-1 by omega)
    grind

-- Assembly. The scaled hypotheses are recorded explicitly, so that
-- no real-field or coercion automation, and no imported data, are needed.
theorem endpoint (p q w X Y g h B v e l : Rat)
    (hp : 1≤p) (hq : 7≤q) (hw : 1≤w)
    (he : 0≤e) (he' : 16*e≤1) (hx : 0≤X) (hX : X≤14+(q-11)*e)
    (hY : 13+(w+1)*e≤Y) (hs : X+Y≤27+(q-10)*e)
    (hg : p*g=p-X) (hy : Y=q*(1+h)) (hv : v=Y-27/2+9*e/2)
    (hh : -1≤h) (hu : h≤1) (hb : h≤B) (hG : h≤g) (hd : v≤p*e)
    (ha : 0≤X+v) (room : l≤p-1 ∨ 2*l≤p+q-2)
    (cp : p≤16 ∨ 17≤p) (cq : q≤13 ∨ 14≤q)
    (c1 : q≤13 → q≤p+w) (c2 : 14≤q → 0<h → q≤p ∧ 4*X≤53)
    (c3 : 14≤q → h≤0 →
      0≤B ∨ 2*w*e≤q+Y-27+9*e ∨ h=0 ∨ (q=14 ∧ w≤13 ∧ q*h≤-2*e)) :
    0≤price p q w X g h B v e ∧
    (1+e)*(l-15)/3 ≤ price p q w X g h B v e := by
  have hn := nn (show 0≤w by grind) he
  have v1 : -1/2≤v := by grind
  suffices b : 0≤price p q w X g h B v e ∧ 17*(l-15)/48 ≤ price p q w X g h B v e by
    by_cases k : 15≤l
    · have := nn (show 0≤1-16*e by grind) (show 0≤l-15 by grind)
      grind
    have := nn (show 0≤1+e by grind) (show 0≤15-l by grind)
    grind
  rcases cq with cq|cq
  · have hh0 : 0≤h := Rat.le_of_mul_le_mul_left (c:=q) (by grind) (by grind)
    have k : v≤q*h+q-13 := by grind
    have := nn (show 0≤13-q by grind) he
    have u : X+v≤14 := by grind
    have a := smallNonneg p q w X g h B v e hp hw he hh0 hb hG ha (by grind) (c1 cq)
    rcases cp with cp|cp
    · grind
    have := smallWide p q w X g h B v e cp hq cq hw he hg hh0 hu hb hG v1 k ha u
    grind
  by_cases k : 0<h
  · obtain ⟨pq,xx⟩ := c2 cq k
    have := high p q w X Y g h B v e (by grind) cq hw he he' hx (by grind) hg
      hy hv (by grind) hb hG hd (by grind)
    grind
  have bk := low p q w X Y g h B v e hw he cq hY hy hv hh hb (by grind) (c3 cq (by grind))
  have cf := cross X v g h ha hG
  have q0 := nn (show 0≤q by grind) (sq h)
  have p0 := nn (show 0≤p by grind) (sq g)
  by_cases pq : q≤p
  · rcases cp with cp|cp
    · grind
    have := nn (show 0≤q-11 by grind) (show 0≤1-16*e by grind)
    have := lowWide p X g h v cp hx (by grind) hg (by grind) v1 ha
    grind
  by_cases k2 : p+q≤32
  · grind
  have := nn (show 0≤q-10 by grind) (show 0≤1-16*e by grind)
  have := lowBoth p q X Y g h (by grind) (by grind) (by grind) (by grind) hg (by grind)
  grind

theorem scaledPair (r x y p q e X Y g h : Rat) (hp : 0<p) (hq : 0<q)
    (he : 0≤e) (hr : r*e=1) (hx : x*e=X) (hy : y*e=Y)
    (hg : p*g=p-X) (hh : Y=q*(1+h)) (hpq : q*x+p*y≤2*r*p*q) : h≤g := by
  have := Rat.mul_le_mul_of_nonneg_left hpq he
  have := congrArg (fun u => 2*u*p*q) hr
  have := congrArg (fun u => q*u) hx
  have := congrArg (fun u => p*u) hy
  have := congrArg (fun u => q*u) hg
  have := congrArg (fun u => p*u) hh
  apply Rat.le_of_mul_le_mul_left (c:=p*q) _ (Rat.mul_pos hp hq)
  grind

theorem unitGap (a : Window r L x y z R p q w) (e Y Z B h : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1) (hy : (y:Rat)*e=Y) (hz : (z:Rat)*e=Z)
    (hh : Y=(q:Rat)*(1+h)) (hb : (w:Rat)*B=w-Z)
    (hq : 14≤(q:Rat)) (ht : h≤0) :
    0≤B ∨ 2*(w:Rat)*e≤q+Y-27+9*e ∨ h=0 ∨ ((q:Rat)=14 ∧ (w:Rat)≤13 ∧ (q:Rat)*h≤-2*e) := by
  obtain ⟨m,_,_,u,_,_⟩ := geometry a
  have q14 : 14≤q := Rat.intCast_le_intCast.mp (by grind)
  have w1 := Rat.intCast_le_intCast.mpr a.hw
  have e0 : 0≤e := by grind
  have q0 : 0<(q:Rat) := by grind
  have rq := congrArg (fun u => (q:Rat)*u) hr
  have k : y≤r*q := by
    apply Rat.intCast_le_intCast.mp
    apply Rat.le_of_mul_le_mul_left _ he
    have := nn (show 0≤(q:Rat) by grind) (show 0≤-h by grind)
    grind
  rcases contact r q y z w a.hr a.hw q14 m k u a.last with b|b|b|b
  · left
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr b) e0
    have := congrArg (fun u => (w:Rat)*u) hr
    apply Rat.le_of_mul_le_mul_left (c:=(w:Rat)) _ (by grind)
    grind
  · right; left
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr b) e0
    grind
  · right; right; left
    have := congrArg (fun i : Int => (i:Rat)*e) b
    exact Rat.le_antisymm ht (Rat.le_of_mul_le_mul_left (c:=(q:Rat)) (by grind) q0)
  · right; right; right
    obtain ⟨b1,b2,b3⟩ := b
    have := Rat.intCast_le_intCast.mpr b2
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr b3) e0
    subst q
    grind

/-- The bound in a single window, using only integral pair and mark conditions.
    The parameters after the window represent the normalized widths and gaps,
    e=1/r, v=Y-d/(2r), and any lower approximation l of the outgoing reach. -/
theorem bound (a : Window r L x y z R p q w) (e X Y Z g h B v l : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1)
    (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (pg : (p:Rat)*g=p-X) (qh : Y=(q:Rat)*(1+h)) (wB : (w:Rat)*B=w-Z)
    (vd : v=Y-27/2+9*e/2)
    (l1 : l≤14*(r:Rat)-9-R-z) (l2 : 2*l≤27*(r:Rat)-9-2*R-z)
    (l3 : 2*l≤27*(r:Rat)-9-R-2*z) :
    0≤price p q w X g h B v e ∧ (1+e)*(l-15)/3≤price p q w X g h B v e := by
  obtain ⟨a1,a2,a3,_,a5,a6⟩ := geometry a
  obtain ⟨k1,k2,k3,k4⟩ := caps a
  have p1 := Rat.intCast_le_intCast.mpr a.hp
  have w1 := Rat.intCast_le_intCast.mpr a.hw
  have q7 := Rat.intCast_le_intCast.mpr k1
  have e0 : 0≤e := by grind
  have q0 : 0<(q:Rat) := by grind
  have eq := congrArg (fun u => (q:Rat)*u) hr
  have y0 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a.hy) e0
  apply endpoint p q w X Y g h B v e l (by grind) (by grind) (by grind) e0
    _ _ _ _ _ pg qh vd _ _ _ _ _ _ _ _ _ _ _ _
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a.hr) e0
    grind
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a.hx) e0
    grind
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a5) e0
    grind
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a1) e0
    grind
  · have u : x+y≤27*r+(q-10) := by
      have := a.triple
      have := a.hz
      omega
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr u) e0
    grind
  · exact Rat.le_of_mul_le_mul_left (c:=(q:Rat)) (by grind) q0
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr k2) e0
    exact Rat.le_of_mul_le_mul_left (c:=(q:Rat)) (by grind) q0
  · have := Rat.intCast_le_intCast.mpr a.last
    exact scaledPair r z y w q e Z Y B h (by grind) q0 e0 hr ze ye wB qh (by grind)
  · have := Rat.intCast_le_intCast.mpr a.first
    exact scaledPair r x y p q e X Y g h (by grind) q0 e0 hr xe ye pg qh (by grind)
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a2) e0
    grind
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a3) e0
    grind
  · rcases a6 with j|j|j <;> have := Rat.intCast_le_intCast.mpr j <;> grind
  · by_cases u : p≤16
    · have := Rat.intCast_le_intCast.mpr u
      grind
    have := Rat.intCast_le_intCast.mpr (show 17≤p by omega)
    grind
  · by_cases u : q≤13
    · have := Rat.intCast_le_intCast.mpr u
      grind
    have := Rat.intCast_le_intCast.mpr (show 14≤q by omega)
    grind
  · intro u
    have := Rat.intCast_le_intCast.mpr (k3 (Rat.intCast_le_intCast.mp (by grind)))
    grind
  · intro u t
    have yq : r*q<y := by
      by_cases b : y≤r*q
      · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr b) e0
        have := Rat.mul_pos q0 t
        grind
      omega
    obtain ⟨s1,s2⟩ := k4 (Rat.intCast_le_intCast.mp (by grind)) yq
    have := Rat.intCast_le_intCast.mpr s1
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr s2) e0
    grind
  · intro u t
    have := unitGap a e Y Z B h he hr ye ze qh wB u t
    grind
end E612.Endpoint

