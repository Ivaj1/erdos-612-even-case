import Inner
/-! Feasible ends for all forced defects. A rational budget per end. -/
namespace E612.Balance
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {N x z q h y w p a b M u v r i j k t : Int}

theorem trunc (hr : 15≤N) (hq : 14≤q) (eh : h=(2*q-27)*N+q-18) :
    (25-q)*h≤(15*N-6)*(q-13) := by
  have hq' : 0≤(q-16)*(2*N*(q-15)+q-33) := by
    by_cases e : 16≤q
    · have := mul (show 0≤N-15 by omega) (show 0≤q-15 by omega)
      exact mul (by omega) (by grind)
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by
      have := mul (show 0≤N by omega) (show 0≤15-q by omega); grind)
  subst h; grind

def endSmall (N x : Int) := 2*x≤15*N-6

theorem outer (l : Local N x z p q w) (hq : 14≤q) (bad : p+q+w<27) :
    endSmall N x := by
  have pp := l.pp; have wp := l.wp
  have kp' := kp l
  let h := (2*q-27)*N+q-18
  let K := x+z+(2*q-27)*N+q-18
  have s := l.pairL; have t := l.pairR
  have b : 2*(q-13)*K≤q*h := by
    have := mul (show 0≤26-q-p-w by omega) (show 0≤K by omega)
    unfold K h at *
    grind
  have t1 := mul (show 0≤25-q by omega) (show 0≤q*h-2*(q-13)*K by omega)
  have t2 := mul (show 0≤q-13 by omega) (show 0≤(25-q)*K-q*x by
    have := mul (show 0≤25-q-p by omega) (show 0≤K by omega)
    unfold K at *; grind)
  have c : 2*x*(q-13)≤(25-q)*h := by
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega); grind
  unfold endSmall
  apply Int.le_of_mul_le_mul_right _ (show 0<q-13 by omega)
  exact Int.le_trans c (trunc l.pos hq rfl)

def theta (N M x u : Int) := 19*M*x-6175*N^2*u
def pi (N M x u : Int) := 17*M*x+475*N^2*u

theorem polyTop (hr : 15≤N) :
    0≤(96*(9*N-12)-6*(5*N-59)-19*(15*N-8))*(45*N-4)*(15*N+12)-24700*N^2*(15*N-8) := by
  have := sq (N-15)
  have := mul (sq (N-15)) (show 0≤N-15 by omega)
  grind

theorem top (hr : 15≤N) (hm : 0<M) (hx : 1≤x) (bd : endSmall N x) (gx : den N x*u=M) :
    0≤(M*(48*(9*N-12)-3*(5*N-59)-15*(15*N-6-2*x))-theta N M x u)*(15*N+12)+19*M*(15*N+12)-6175*N^2*M := by
  let K := 45*N-4
  let d := 15*N+12
  have hd : 0<d := by unfold d; omega
  have hk : 0<K := by unfold K; omega
  have hdx : 0<den N x := by unfold den; omega
  have hu : 0≤u := by
    apply Int.le_of_mul_le_mul_left _ hdx
    rw [gx]; omega
  have enough : 0≤24700*N^2-11*K*den N x := by
    have := mul (show 0≤45*N-den N x by unfold den; unfold endSmall at *; omega)
      (show 0≤K by omega)
    have := sq N
    unfold K at *
    grind
  have f := mul (mul hu (show 0≤15*N-6-2*x by unfold endSmall at *; omega))
    (mul (show 0≤d by omega) enough)
  have h := mul (show 0≤M by omega) (polyTop hr)
  apply Int.le_of_mul_le_mul_left _ hk
  unfold K d at *
  unfold theta
  subst M
  unfold den at *
  grind (ringSteps := 400000)

theorem bottom (hr : 15≤N) (hm : 0<M) (hx : 1≤x) (bd : endSmall N x) (gx : den N x*u=M) :
    0≤(theta N M x u-53*M*(x-1))*(15*N+12)-19*M*(15*N+12)+6175*N^2*M := by
  have hdx : 0<den N x := by unfold den; omega
  have hu : 0≤u := by
    apply Int.le_of_mul_le_mul_left _ hdx
    rw [gx]; omega
  have c : 0≤24700*N^2-34*den N x*(15*N+12) := by
    have := mul (show 0≤45*N-den N x by unfold den; unfold endSmall at *; omega)
      (show 0≤15*N+12 by omega)
    have := mul (show 0≤N-15 by omega) (show 0≤N by omega)
    grind
  have := mul c (mul hu (show 0≤x-1 by omega))
  unfold theta
  unfold den at *
  subst M
  grind

def cash (N x z : Int) := 3*(5*N-59)+5*(x-1)+15*(15*N-6-2*z)

theorem margin (hr : 15≤N) (hm : 0<M) (hx : 1≤x) (hz : 1≤z)
    (bx : endSmall N x) (bz : endSmall N z) (gx : den N x*u=M) (gz : den N z*v=M) :
    M*cash N x z≤48*M*(9*N-11-x)+theta N M x u-theta N M z v := by
  unfold cash
  have := bottom hr hm hx bx gx
  have := top hr hm hz bz gz
  apply Int.le_of_mul_le_mul_right _ (show 0<15*N+12 by omega)
  grind
end E612.Balance
