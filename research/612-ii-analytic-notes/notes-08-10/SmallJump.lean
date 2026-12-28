import Secant
/-! Uniform estimates for short increments and small centre excesses. -/
namespace E612.Balance
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {N x z q h y w p a b M u v r i j k t : Int}

theorem boundU (j : Jump N M x a u) (ha : 0≤a) (hk : 0≤k)
    (d : den N x≤i*N) (b : i*i*(k+a)≤1900*a) : M*k≤u := by
  have hr := j.hn; have hx := j.hx; have he := j.endp; have hm := j.hm
  have d' : den N (x-a)≤i*N := by unfold den at *; omega
  have dpos : 0≤den N x := by unfold den; omega
  have s := mul (show 0≤i*N-den N x by omega) (show 0≤i*N by omega)
  have t := mul (show 0≤i*N-den N (x-a) by omega) dpos
  have l : prod N x a≤i^2*N^2 := by unfold prod; grind
  have f := mul (show 0≤i^2*N^2-prod N x a by omega)
    (mul (show 0≤M by omega) (show 0≤k+a by omega))
  have g := mul (show 0≤1900*a-i*i*(k+a) by omega) (mul (show 0≤M by omega) (sq N))
  have := j.rule
  apply Int.le_of_mul_le_mul_right _ (prodLo j).2
  grind

theorem four (l : Jump N M x (14-w) u) (f : Jump N M z (14-p) v)
    (hp : 1≤p) (hw : 1≤w) (ha : 14-w≤3) (sm : p+w≤13)
    (left : 14*x≤p*(x+z+N-4)) (right : 14*z≤w*(x+z+N-4)) :
    0≤16*M*(p+14+w-27)+u+v := by
  have hr := l.hn; have hm := l.hm
  have e : 2≤14-w ∧ p≤2 := by omega
  by_cases t : p+w=12
  · have eq : w=11 ∧ p=1 := by omega
    have bx : 2*x≤N-4 := by grind
    have bz : 2*z≤11*(N-4) := by grind
    have s := boundU (k:=16) (i:=17) l (by omega) (by omega) (by unfold den; omega) (by omega)
    have g := boundU (k:=0) (i:=37) f (by omega) (by omega) (by unfold den; omega) (by omega)
    grind
  have t' : p+w=13 := by omega
  have g := coarse f
  have lss : loss (14-p)≤13 := by unfold loss; omega
  have d := mul (show 0≤M by omega) (show 0≤13-loss (14-p) by omega)
  have s : M*7≤u := by
    by_cases c : w=12
    · have eq : p=1 := by omega
      have bx : x≤N-4 := by grind
      exact boundU (i:=19) l (by omega) (by omega) (by unfold den; omega) (by omega)
    have eq : w=11 ∧ p=2 := by omega
    have bx : x≤2*(N-4) := by grind
    exact boundU (i:=23) l (by omega) (by omega) (by unfold den; omega) (by omega)
  rw [show p+14+w-27=0 by omega]
  grind

theorem low (hr : 15≤N) (hq : 1≤q) (hc : q≤13) (hp : 1≤p) (hw : 1≤w)
    (sum : x+z≤9*(N+1)) (hk : 0<k)
    (eq : k=x+z+(2*q-27)*N+q-18)
    (pq : q*(x+z)≤(p+w)*k) :
    loss (q-w)+loss (q-p)≤32*(p+q+w-27) := by
  have hq' : 10≤q := by
    by_cases h : q≤9
    · have := mul (show 0≤9-q by omega) (show 0≤N by omega)
      grind
    omega
  have fs : (q=13 ∧ 15≤p+w) ∨ (q=12 ∧ 18≤p+w) ∨
      (q=11 ∧ 25≤p+w) ∨ (q=10 ∧ 45≤p+w) := by
    by_cases h : q=13
    · left; refine ⟨h,?_⟩
      by_cases cc : p+w≤14
      · have := mul (show 0≤14-p-w by omega) (show 0≤k by omega)
        grind
      omega
    right
    by_cases h : q=12
    · left; refine ⟨h,?_⟩
      by_cases cc : p+w≤17
      · have := mul (show 0≤17-p-w by omega) (show 0≤k by omega)
        grind
      omega
    right
    by_cases h : q=11
    · left; refine ⟨h,?_⟩
      by_cases cc : p+w≤24
      · have := mul (show 0≤24-p-w by omega) (show 0≤k by omega)
        grind
      omega
    right
    refine ⟨by omega,?_⟩
    have e : q=10 := by omega
    by_cases cc : p+w≤44
    · have := mul (show 0≤44-p-w by omega) (show 0≤k by omega)
      grind
    omega
  unfold loss
  omega
end E612.Balance
