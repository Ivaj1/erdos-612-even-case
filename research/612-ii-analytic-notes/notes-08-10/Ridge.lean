import Std
/-! A two-pole comparison for a single rational function. Here N = r-1. -/
namespace E612.Balance
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {N x z q h y w p a b M u v r i j k t : Int}

theorem mul {a b : Int} (u : 0≤a) (v : 0≤b) : 0≤a*b := Int.mul_nonneg u v
theorem sq (x : Int) : 0≤x*x := by
  rcases Int.le_total 0 x with h|h
  · exact mul h h
  exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem cubic14 (hr : 15≤N) (hx : 0≤x) (lim : x≤9*N) :
    0 ≤ 16*x^3-824*N*x^2+6445*N^2*x+25*N^3 := by
  have e := mul (show 0≤9*N-x by omega) (show 0≤680*N-16*x by omega)
  have e' := mul (show 0≤16*x^2-824*N*x+6445*N^2 by have := sq N; grind) hx
  have := mul (sq N) (show 0≤N by omega)
  grind

theorem cubic15 (hr : 15≤N) (hx : 0≤x) :
    0 ≤ 176*x^3-456*N*x^2-1345*N^2*x+3525*N^3 := by
  by_cases h : x≤3*N
  · have := mul (show 0≤528*x+1448*N by omega) (sq (3*x-8*N))
    have := mul (show 0≤2503*N-603*x by omega) (sq N)
    grind
  have := mul (show 0≤880*x+2472*N by omega) (sq (10*x-27*N))
  have := mul (show 0≤5215*x-9897*N by omega) (sq N)
  grind

theorem high15 (hr : 15≤N) (hx : 0≤x) (hq : 15≤q)
    (eh : h=(2*q-27)*N+q-18) :
    5*(3*N+x)*((27-q)*h-2*(2*q-27)*x) ≤ 2*q*(x+h)*(6*N-x) := by
  by_cases e : q=15
  · subst q; subst h; grind
  have hn : 0≤N := by omega
  have c : 0≤45*N^2-31*N*x-18*N+6*x^2+58*x := by
    have := sq (12*x-31*N)
    have := mul (show 0≤N-15 by omega) hn
    grind
  have d : 0≤189*N^2-87*N*x-27*N+18*x^2-93*x := by
    have := sq (6*x-15*N-16)
    have := mul hn hx
    have := mul (show 0≤N-15 by omega) hn
    grind
  have f := mul (show 0≤q-16 by omega) d
  have g := mul (sq (q-16)) (show 0≤54*N^2+6*N*x+27*N+3*x by
    have := sq N
    have := mul hn hx
    grind)
  subst h
  grind

def base (N x : Int) := (15*N+4*x)^2

theorem trans (hd : 0<j) (h1 : k*j≥i*t) (h2 : y*j≤i*p)
    (h3 : 0≤p) (h4 : 0≤t) : k*p≥y*t := by
  have := mul (show 0≤k*j-i*t by omega) h3
  have := mul (show 0≤i*p-y*j by omega) h4
  apply Int.le_of_mul_le_mul_left _ hd
  grind

theorem ridge (hr : 15≤N) (hx : 0≤x) (lim : x≤9*N) (hq : 14≤q)
    (eh : h=(2*q-27)*N+q-18) (hp : 0<h) :
    (1900*N^2-base N x)*(q*(x+h)) ≥
    (8*((27-q)*h-2*(2*q-27)*x))*base N x := by
  have nn := mul (show 0≤q by omega) (show 0≤x+h by omega)
  have pn : 0≤base N x := by unfold base; have := sq (15*N+4*x); grind
  by_cases e : q=14
  · apply trans (i:=4*(13*N-2*x)) (j:=7*(N+x)) (by omega) _ _ nn pn
    · have := cubic14 hr hx lim
      unfold base; grind
    subst q; subst h; grind
  apply trans (i:=16*(6*N-x)) (j:=5*(3*N+x)) (by omega) _ _ nn pn
  · have := cubic15 hr hx
    unfold base; grind
  have := high15 hr hx (show 15≤q by omega) eh
  grind
end E612.Balance
