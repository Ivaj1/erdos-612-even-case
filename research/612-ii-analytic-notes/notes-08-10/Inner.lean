import SmallJump
/-! A uniform core. No assumption on the sign or the order of its steps. -/
namespace E612.Balance
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {N x z q h y w p a b M u v r i j k t : Int}

structure Local (N x z p q w : Int) : Prop where
  pos : 15≤N
  xp : 1≤x
  zp : 1≤z
  pp : 1≤p
  qp : 1≤q
  wp : 1≤w
  pairL : q*x≤p*(x+z+(2*q-27)*N+q-18)
  pairR : q*z≤w*(x+z+(2*q-27)*N+q-18)

theorem kp (l : Local N x z p q w) : 0<x+z+(2*q-27)*N+q-18 := by
  have h := l.pp
  have := Int.mul_pos (show 0<q from l.qp) (show 0<x from l.xp)
  have f := l.pairL
  by_cases e : x+z+(2*q-27)*N+q-18≤0
  · have := mul (show 0≤p by omega) (show 0≤ -(x+z+(2*q-27)*N+q-18) by omega)
    grind
  omega

theorem inside (l : Local N x z p q w)
    (left : Jump N M x (q-w) u) (right : Jump N M z (q-p) v)
    (sz : 14≤q ∨ x+z≤9*(N+1)) :
    0≤16*M*(p+q+w-27)+u+v := by
  have pp := l.pp; have qp := l.qp; have wp := l.wp
  have hr := l.pos; have hm := left.hm
  have kpos := kp l
  have s := l.pairL; have t := l.pairR
  by_cases cheap : loss (q-w)+loss (q-p)≤32*(p+q+w-27)
  · have := coarse left
    have := coarse right
    have := mul (show 0≤M by omega) (show 0≤32*(p+q+w-27)-loss (q-w)-loss (q-p) by omega)
    grind
  have big : 14≤q := by
    by_cases e : q≤13
    · exact False.elim (cheap (low (x:=x) (z:=z) hr qp e pp wp (by omega) kpos (by grind) (by grind)))
    omega
  by_cases both : 4≤q-w ∧ 4≤q-p
  · let h := (2*q-27)*N+q-18
    let K := x+z+(2*q-27)*N+q-18
    have hp : 0<h := by
      have := mul (show 0≤q-14 by omega) (show 0≤N by omega)
      unfold h; grind
    have a := side left both.1 big (h:=h) (k:=K) rfl hp (by unfold K h; grind)
    have b := side right both.2 big (h:=h) (k:=K) rfl hp (by unfold K h; grind)
    apply Int.le_of_mul_le_mul_left _ kpos
    unfold K h at a b
    grind
  unfold loss at cheap
  have eq : q=14 ∧ p+w≤13 := by omega
  have ne := eq.1
  subst q
  by_cases e : 14-w≤3
  · exact four left right pp wp e eq.2 (by grind) (by grind)
  have := four right left wp pp (by omega) (by omega) (by grind) (by grind)
  grind
end E612.Balance
