import Seams
namespace E612.OddGap
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r L x y z v p q w t h j : Int}
open Seams
structure Data (r t h : Int) : Prop where
  index : 5≤t
  parity : 2*h+1=3*t
  rank : 2*t-2≤r

theorem smallQ (s : Data r t h) (hp : 1≤p) (hq : 1≤q)
    (c : 2*q≤h-1) (len : p+q≤2*h-1) :
    0<r*((h-1)*p+h*q-2*p*q)+q*q-t*p := by
  rcases s with ⟨l,b,d⟩
  have := nn (nn (show 0≤r by omega) (show 0≤p by omega)) (show 0≤h-1-2*q by omega)
  have := nn (nn (show 0≤r by omega) (show 0≤h by omega)) (show 0≤q-1 by omega)
  have := nn (show 0≤r-2*t+2 by omega) (show 0≤h by omega)
  have := nn (show 0≤t by omega) (show 0≤2*h-1-q-p by omega)
  have := nn (show 0≤t by omega) (show 0≤q-1 by omega)
  have := nn (show 0≤q by omega) (show 0≤q by omega)
  by_cases e : q=1
  · subst q
    have := nn (show 0≤r by omega) (nn (show 0≤p-1 by omega) (show 0≤h-3 by omega))
    have := nn (show 0≤r-2*t+2 by omega) (show 0≤h-3 by omega)
    have := nn (show 0≤t-5 by omega) (show 0≤3*t-4 by omega)
    have := congrArg (fun i:Int => i*t) b
    grind
  have := nn (show 0≤t by omega) (show 0≤q-2 by omega)
  grind

theorem basic (s : Data r t h) (e : q≤p) (hp : 1≤p) (hq : 1≤q) (len : p+q≤2*h-1) :
    0<r*((h-1)*p+h*q-2*p*q)+q*q-t*p := by
  by_cases c : 2*q≤h-1
  · exact smallQ s hp hq c len
  rcases s with ⟨l,b,d⟩
  have := nn (show 0≤2*h-1-q-p by omega)
    (show 0≤r*(2*q-h+1)+t by
      have := nn (show 0≤r by omega) (show 0≤2*q-h+1 by omega);grind)
  let j := h-1-q
  have a : 0<h*h-(t+2)*h+1 := by
    have := nn (show 0≤h-7 by omega) (show 0≤h-t-2 by omega)
    grind
  have k : 0≤j*((2*j+1)*r+j-2*h+2-t) := by
    by_cases v : j=0
    · rw [v];simp
    have := nn (show 0≤2*j-2 by unfold j;omega) (show 0≤r by omega)
    exact nn (show 0≤j by unfold j;omega) (by grind)
  unfold j at k
  grind

theorem boundUnit (s : Data r t h) (hq : 1≤q) (e : q≤p) (len : p+q=2*h) :
    0<r*(h*p+h*q-2*p*q)+q*q-t*p := by
  rcases s with ⟨l,b,d⟩
  have j := nn (show 0≤h-t-2 by omega) (show 0≤h by omega)
  have q0 := nn (show 0≤r-2*t+2 by omega) (nn (show 0≤h-q by omega) (show 0≤h-q by omega))
  rw [show p=2*h-q by omega]
  have q1 : 0≤(4*t-3)*(h-q)*(h-q-1) := by
    by_cases k : h=q
    · rw [k];simp
    exact nn (nn (by omega) (by omega)) (by omega)
  have := congrArg (fun i:Int => i*(h-q)) b
  have j1 := nn (show 0≤q by omega) (show 0≤q by omega)
  grind

theorem boundHigh (s : Data r t h) (e : q<p) (len : p+q=2*h) :
    0<r*((h-1)*p+h*q-2*p*q+h-1)+p*q-t*p+(p-q)*(p-q)-t := by
  rcases s with ⟨l,b,d⟩
  have := nn (show 0≤r by omega) (nn (show 0≤p-h-1 by omega) (show 0≤2*(p-h)+1 by omega))
  have := nn (show 0≤h-t-2 by omega) (show 0≤h by omega)
  have k : 0≤(6*(p-h)-t)*(6*(p-h)-t) := by
    by_cases z : 0≤6*(p-h)-t
    · exact nn z z
    have := nn (show 0≤t-6*(p-h) by omega) (show 0≤t-6*(p-h) by omega)
    grind
  have := nn (show 0≤t-5 by omega) (show 0≤8*t+8 by omega)
  have := congrArg (fun i:Int => i*t) b
  have := congrArg (fun i:Int => i*h) b
  rw [show q=2*h-p by omega]
  grind
end E612.OddGap
