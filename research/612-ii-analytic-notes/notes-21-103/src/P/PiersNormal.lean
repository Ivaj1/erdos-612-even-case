import PiersFree
import PiersPoints
namespace E612.Piers
open E612.Dock (Step cost lit low flip)
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

open Endpoint
open Dock (estimate)
theorem extras (a : Window r L x y z R p q w) (e Y Z h : Rat) (he : 0<e)
    (hr : (r:Rat)*e=1) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (qh : Y=(q:Rat)*(1+h)) (h0 : 0<h) :
      ((q:Rat)=10 → 10≤(p:Rat)+w) ∧ ((q:Rat)=9 → 11≤(p:Rat)+w ∨
        ((p:Rat)+w=10 ∧ (5*e=1 ∨ (4*e=1 ∧ (2≤(w:Rat) ∨ ((w:Rat)=1 ∧ 4*Z≤3)))))) := by
  have v : r*q<y := by
    by_cases b : y≤r*q
    · have := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr b) (Rat.le_of_lt he)
      have := Rat.mul_pos (pos a.hq) h0
      have := congrArg (fun t => t*(q:Rat)) hr;grind
    omega
  obtain ⟨j,k,g⟩ := squeeze a v
  constructor
  · intro t
    have l : q=10 := Rat.intCast_inj.mp (by grind)
    have := Rat.intCast_le_intCast.mpr (j l);grind
  intro t
  have l : q=9 := Rat.intCast_inj.mp (by grind)
  have h1 := enough a; have h2 := a.hr;have h3:=a.hw
  by_cases b : 11≤p+w
  · have := Rat.intCast_le_intCast.mpr b;grind
  have c : p+w=10 := by omega
  have := congrArg (fun t : Int => (t:Rat)) c
  rcases (show r=4 ∨ r=5 by omega) with rfl|rfl
  · by_cases bw : w=1
    · have := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (g l c rfl bw)) (Rat.le_of_lt he)
      grind
    have := Rat.intCast_le_intCast.mpr (show 2≤w by omega);grind
  grind

def lower (p q w h e Z : Rat) :=
  p+q-18-(q-6)*e+(18-2*q-(q+6)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z

theorem convert (hr : 3≤r ∧ r≤5) (hq : 1≤q) {h e Z : Rat}
    (re : (r:Rat)*e=1) (yh : (y:Rat)*e=(q:Rat)*(1+h)) (ze : (z:Rat)*e=Z)
    (eq : R=18*r-6+w-y-z) (paid : 0≤fine r p q w y z) :
    2*rate r*(edgeLine r R z:Rat)≤lower p q w h e Z := by
  unfold fine at paid
  rw [←eq] at paid
  have := Rat.intCast_le_intCast.mpr paid
  have := congrArg (fun t => t*(z:Rat)) yh
  have := congrArg (fun t => t*(q:Rat)) yh
  apply Rat.le_of_mul_le_mul_left _ (pos hq)
  have ep : eps r=e := by
    have := (scaling hr).2.1
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (pos (show 1≤r by omega)) <;> grind
  unfold rate lower;rw [ep]
  clear ep
  unfold margin at *
  rcases (show r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl
  · have eq0 : e=1/3 := by grind
    subst e;subst Z;grind
  · have eq0 : e=1/4 := by grind
    subst e;subst Z;grind
  have eq0 : e=1/5 := by grind
  subst e;subst Z;grind

theorem normalized (a : Window r L x y z R p q w) (e X Y Z g h B v : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1) (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (pg : (p:Rat)*g=p-X) (qh : Y=(q:Rat)*(1+h)) (wB : (w:Rat)*B=w-Z)
    (vd : v=Y-9+3*e) :
    0≤price p q w X g h B v e ∧
    lower p q w h e Z≤2*price p q w X g h B v e := by
  have sc {i j : Int} (t : i≤j) : (i:Rat)*e≤(j:Rat)*e :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr t) (Rat.le_of_lt he)
  have e0 := Rat.le_of_lt he
  have h0 := Rat.intCast_le_intCast.mpr a.hp
  have h1 := Rat.intCast_le_intCast.mpr a.hq
  have h2 := Rat.intCast_le_intCast.mpr a.hw
  have e4 := sc a.hr.1
  have hg := scaledPair r x y p q e X Y g h (pos a.hp) (pos a.hq) e0 hr xe ye pg qh
    (by have := Rat.intCast_le_intCast.mpr a.first; grind)
  have hb := scaledPair r z y w q e Z Y B h (pos a.hw) (pos a.hq) e0 hr ze ye wB qh
    (by have := Rat.intCast_le_intCast.mpr a.last; grind)
  have x0 := sc a.hx
  have y0 := sc a.hy
  have ht := a.triple; have hx := a.hx;have hz := a.hz
  have o := a.mark; have i := a.stop;unfold lit at o i
  have l := a.left; have f := a.right
  have j := sc (show x+y≤18*r+q-7 by omega)
  have k := sc (show y≤18*r+q-8 by omega)
  have b := sc (show 2*w+18*r≤2*y+6 by omega)
  have u := sc (show 2*y+6≤18*r+2*p by omega)

  have z0 := sc a.hz
  have vz := Rat.intCast_le_intCast.mpr (enough a).2
  have vq := Rat.intCast_le_intCast.mpr (enough a).1
  have hh : -1≤h := Rat.le_of_mul_le_mul_left (c:=(q:Rat)) (by grind) (pos a.hq)
  have hh' : h≤1 := Rat.le_trans hg (Rat.le_of_mul_le_mul_left (c:=(p:Rat)) (by grind) (pos a.hp))
  have := nn (Rat.le_of_lt (pos a.hw)) (show 0≤B-h by grind)
  have := nn (Rat.le_of_lt (pos a.hw)) e0
  have t := congrArg (fun i : Int => (i:Rat)*e) ht
  obtain ⟨s,n,m,key⟩ := estimate (by grind) (by grind) e0 pg qh (by grind) wB hh hg hb
    (by grind) (show 0≤v by grind) vd rfl
  refine ⟨?_,key⟩
  refine free (by grind) (by grind) (by grind) e0 (by grind) qh hh'
    (by grind) (by grind) vd (by grind) ?_ s n m key (extras a e Y Z h he hr ye ze qh)
  rcases (show q≤8 ∨ q=9 ∨ q=10 ∨ 11≤q by omega) with c|rfl|rfl|c
  · have := Rat.intCast_le_intCast.mpr c;grind
  · grind
  · grind
  have := Rat.intCast_le_intCast.mpr c;grind
end E612.Piers
