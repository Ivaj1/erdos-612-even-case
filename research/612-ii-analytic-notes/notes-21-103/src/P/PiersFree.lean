import PiersShape
namespace E612.Piers
open E612.Dock (Step cost lit low flip)
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

open Endpoint
open Dock (estimate slip)

theorem squeeze (a : Window r L x y z R p q w) (o : r*q<y) :
    (q=10 → 10≤p+w) ∧ (q=9 → 11≤p+w ∨ 4≤r) ∧
    (q=9 → p+w=10 → r=4 → w=1 → z≤3) := by
  have := a.hr; have := enough a;have := a.hp; have := a.hw
  have h := a.mark;have j := a.stop;unfold lit at h j
  have := a.left; have := a.right; have := a.triple;have := a.first;have := a.last
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    by_cases b : p+w=9
    · have : w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> grind
    omega
  · rintro rfl
    by_cases b : p+w=10
    · have v : 9*(x+z)≤10*(18*r-y) := by
        have := congrArg (fun j => j*(18*r-y)) b; grind
      omega
    omega
  · rintro rfl hv rfl rfl;omega

theorem free {p q w Y h e v J Z : Rat}
    (hp : 1≤p) (hw : 1≤w) (hq : 5≤q) (he : 0≤e) (ee : 3*e≤1)
    (h1 : Y=q*(1+h)) (h2 : h≤1)
    (pv : w*e≤v) (vp : v≤p*e) (vy : v=Y-9+3*e)
    (sum : 19≤p+q+w) (qi : q≤8 ∨ q=9 ∨ q=10 ∨ 11≤q)
    (lo : 0≤slip p q w h e)
    (e1 : (3*q+4*w)*h*h-4*(v-w*e)*h≤2*J)
    (e2 : p*h*h+(1+h)*slip p q w h e+(3*q+4*w)*h*h-4*(v-w*e)*h≤2*J)
    (e3 : p+q-18-(q-6)*e+(18-2*q-(q+6)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J)
    (extra : 0<h →
      (q=10 → 10≤p+w) ∧ (q=9 → 11≤p+w ∨
        (p+w=10 ∧ (5*e=1 ∨ (4*e=1 ∧ (2≤w ∨ (w=1 ∧ 4*Z≤3))))))) :
    0≤J := by
  by_cases neg : h≤0
  · have := nn (show 0≤3*q+4*w by grind) (sq h)
    have := nn (show 0≤v-w*e by grind) (show 0≤ -h by grind)
    grind
  have u := nn (show 0≤w-1 by grind) he
  have f := nn (show 0≤w-1 by grind) (sq h)
  have j := nn (show 0≤w-1 by grind) he
  have g := nn u (show 0≤h by grind)
  have k := nn (show 0≤1-3*e by grind) (show 0≤h by grind)
  have z := nn (show 0≤w-1 by grind) (show 0≤h by grind)
  have l := congrArg (fun t => t*h) vy
  have m := congrArg (fun t => t*h) h1
  have a := sq h
  have low : p+w+q-18-(q-6)*e+(18-2*q+(4*w-q-6)*e)*h+3*w*h*h≤2*J := by
    unfold slip at e2;grind
  obtain ⟨f10,f9⟩ := extra (by grind)
  rcases qi with q0|rfl|q1
  · have := nn (show 0≤p+4*w-q by grind) (sq h)
    have := nn (show 0≤1+h by grind) lo
    have := nn (show 0≤8-q by grind) (show 0≤h by grind)
    have := nn (show 0≤e by grind) (show 0≤h by grind)
    grind

  · rcases f9 rfl with big|⟨t,eq|⟨eq,ww|⟨ww,zz⟩⟩⟩
    · have := sq (h-11/18)
      have := nn (show 0≤p-3 by
        by_cases o : p≤3
        · have := nn (show 0≤3-p by grind) he;grind
        grind) (show 0≤1-3*e by grind)
      grind
    · have := congrArg (fun u => u*h) eq
      have := congrArg (fun u => u*p) eq
      grind
    · have := congrArg (fun u => u*h) eq
      have := nn (show 0≤w-2 by grind) (sq h)
      have := nn (show 0≤w-2 by grind) (nn he (show 0≤h by grind))
      have := sq (h-1/6);grind
    · have := congrArg (fun u => u*h) eq
      have := congrArg (fun u => u*p) eq
      have := congrArg (fun u => u*Z) eq
      have := nn (show 0≤3-4*Z by grind) (show 0≤h by grind)
      grind
  have := nn (show 0≤q by grind) (show 0≤h by grind)
  have : 3≤p := by
    by_cases a : p≤3
    · have := nn (show 0≤3-p by grind) he;grind
    grind
  have := nn (show 0≤p-3 by grind) (show 0≤1-3*e by grind)
  have := nn (show 0≤q-6 by grind) (show 0≤1-3*e by grind)
  have := nn (show 0≤q+2 by grind) k
  have := nn (show 0≤q-10 by grind) (show 0≤h by grind)
  rcases q1 with rfl|q1
  · have := f10 rfl;grind
  grind
end E612.Piers
