import CapeWide
namespace E612.Cape
open Harbor Endpoint
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

variable {T i j k : Int}
theorem stronger (a : Window T r L x y z R i j k) (e X Y Z g h B v : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1) (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (pg : (i:Rat)*g=i-X) (qh : Y=(j:Rat)*(1+h)) (wB : (k:Rat)*B=k-Z)
    (vd : v=Y-3*(T:Rat)/2+T*e/2) :
    (T=7 → (i:Rat)+j-26≤8*(price i j k X g h B v e)) := by
  have pos {n : Int} (n1 : 1≤n) : 0<(n:Rat) := by have := Rat.intCast_le_intCast.mpr n1;grind
  have sc {u v : Int} (t : u≤v) : (u:Rat)*e≤(v:Rat)*e :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr t) (Rat.le_of_lt he)
  have e0 := Rat.le_of_lt he
  have h0 := Rat.intCast_le_intCast.mpr a.hp
  have h2 := Rat.intCast_le_intCast.mpr a.hw
  have e4 := sc a.hr
  have hg := scaledPair r x y i j e X Y g h (pos a.hp) (pos a.hq) e0 hr xe ye pg qh
    (by have := Rat.intCast_le_intCast.mpr a.first; grind)
  have hb := scaledPair r z y k j e Z Y B h (pos a.hw) (pos a.hq) e0 hr ze ye wB qh
    (by have := Rat.intCast_le_intCast.mpr a.last; grind)
  have x0 := sc a.hx
  have y0 := sc a.hy
  have ht := a.triple;have hw := a.hw
  have o := a.mark; have m := a.stop;unfold Harbor.lit at o m
  have l := a.left; have f := a.right
  have b := sc (show 2*k+3*T*r+1≤2*y+T by omega)
  have u := sc (show 2*y+T≤3*T*r+2*i by omega)
  have vz := Rat.intCast_le_intCast.mpr (enough a).2
  have hh : -1≤h := Rat.le_of_mul_le_mul_left (c:=(j:Rat)) (by grind) (pos a.hq)
  have hh' : h≤1 := Rat.le_trans hg (Rat.le_of_mul_le_mul_left (c:=(i:Rat)) (by grind) (pos a.hp))
  have := nn (show 0≤(k:Rat)-1 by grind) e0
  have := congrArg (fun n : Int => (n:Rat)*e) ht
  have := congrArg (fun n => n*(T:Rat)) hr
  obtain ⟨s,n,v1,_⟩ := estimate (by grind) (by grind) e0 pg qh (by grind) wB hh hg hb
    (by grind) (show 0≤v by grind) vd rfl
  have low := payment a.ht (by grind) (by grind) (enough a).1 e0 (by grind)
    (by grind) (by grind) (by grind) qh hh' vd (by grind) n v1

  intro et
  subst T
  have := Rat.intCast_le_intCast.mpr (enough a).1
  have := nn (show 0≤(i:Rat) by grind) (show 0≤1-16*e by grind)
  unfold Lower Harbor.cut at low
  by_cases cp : 0≤h
  · have := nn (show 0≤(j:Rat) by grind) cp;grind
  have c0 : 21≤2*(j:Rat) := by
    by_cases d0 : j≤10
    · have := Rat.intCast_le_intCast.mpr d0
      have := nn (show 0≤(j:Rat) by grind) (show 0≤-h by grind)
      grind
    have := Rat.intCast_le_intCast.mpr (show 11≤j by omega);grind
  have := nn (show 0≤v-(k:Rat)*e by grind) (show 0≤ -h by grind)
  have := nn (show 0≤2*(j:Rat)-21 by grind) (sq (4*h+1))
  have := nn (show 0≤(k:Rat) by grind) (sq h)
  have := nn (show 0≤(j:Rat)-7 by grind) (show 0≤1-16*e by grind)
  have := nn (nn (show 0≤(j:Rat)-7 by grind) e0) (show 0≤ -h by grind)
  have := sq h
  unfold slip at v1;grind

theorem tight (a : Window 7 r L x y z R p q w) :
    enoughPay p q (single 7 r x y z p q w) := by
  let e := eps r
  let v := X r y-3*(7:Rat)/2+7*e/2
  obtain ⟨he,hr,_⟩ := scaling a.hr
  have i := gap r x a.hp
  have j := gap r y a.hq
  have u := gap r z a.hw
  have j' : X r y=(q:Rat)*(1+ -g r y q) := by grind
  have k := normalized a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl
  have f := stronger a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl rfl
  have eq : single 7 r x y z p q w=Endpoint.price p q w (X r x) (g r x p)
      (-g r y q) (g r z w) v e := by
    rw [← Endpoint.identity p q w (X r x) (X r z) (g r x p) (-g r y q)
      (g r z w) v e (by grind)]
    unfold single edge half U v e
    grind
  rw [eq]
  have := Rat.intCast_le_intCast.mpr a.hw
  unfold Lower Harbor.cut at k;unfold enoughPay;grind

theorem funded (a : Entry r L x y z R p q w) :
    enoughPay p q (single 7 r x y z p q w) := by
  by_cases hm : 21*r-7≤2*(R+z)
  · exact wideBill a hm
  have := a.hr;have :=a.hL;have :=a.hx
  have no := a.start;unfold Cape.lit at no
  exact tight (L:=L) (R:=R) ⟨Or.inl rfl,by omega,a.hL,a.hR,a.hx,a.hy,a.hz,
    a.hp,a.hq,a.hw,a.triple,a.left,a.right,a.first,a.last,by unfold Harbor.lit;omega,by unfold Harbor.lit;omega⟩
end E612.Cape
