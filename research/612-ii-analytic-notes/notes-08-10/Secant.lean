import Ridge
/-! Integer secants for the primitive -x - 475*N^2/(15*N+4*x+8). -/
namespace E612.Balance
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {N x z q h y w p a b M u v r i j k t : Int}

def den (N x : Int) := 15*N+4*x+8
def prod (N x a : Int) := den N x * den N (x-a)

structure Jump (N M x a u : Int) : Prop where
  hn : 15≤N
  hm : 0<M
  hx : 1≤x
  endp : 1≤x-a
  bound : x≤9*N
  rule : (u+M*a)*prod N x a = 1900*N^2*(M*a)

theorem prodLo (h : Jump N M x a u) : 225*N^2≤prod N x a ∧ 0<prod N x a := by
  have := h.hn; have := h.hx; have := h.endp
  have := Int.mul_pos (show 0<15*N by omega) (show 0<15*N by omega)
  have b := Int.mul_le_mul_of_nonneg_left (show 15*N≤den N x by unfold den; omega)
    (show 0≤15*N by omega)
  have c := Int.mul_le_mul_of_nonneg_left (show 15*N≤den N (x-a) by unfold den; omega)
    (show 0≤den N x by unfold den; omega)
  unfold prod
  grind

theorem prodHi (h : Jump N M x a u) (ha : 0≤a) : prod N x a≤2704*N^2 := by
  have := h.hn; have := h.hx; have := h.endp; have := h.bound
  have b := Int.mul_le_mul_of_nonneg_left (show den N x≤52*N by unfold den; omega)
    (show 0≤52*N by omega)
  have c := Int.mul_le_mul_of_nonneg_left (show den N (x-a)≤52*N by unfold den; omega)
    (show 0≤den N x by unfold den; omega)
  unfold prod
  grind

def loss (a : Int) := max a (-16*a)

theorem coarse (h : Jump N M x a u) : 0≤2*u+M*loss a := by
  obtain ⟨hl,hp⟩ := prodLo h
  have hm := h.hm
  have eq := h.rule
  apply Int.le_of_mul_le_mul_right _ hp
  unfold loss
  by_cases e : 0≤a
  · have e' := prodHi h e
    have := mul (mul (show 0≤M by omega) e) (show 0≤3800*N^2-prod N x a by have := sq N; grind)
    rw [show max a (-16*a)=a by omega]
    grind
  have := mul (show 0≤9*prod N x a-1900*N^2 by have := sq N; grind)
    (mul (show 0≤M by omega) (show 0≤ -a by omega))
  rw [show max a (-16*a)= -16*a by omega]
  grind

theorem center (h : Jump N M x a u) (ha : 4≤a) : prod N x a≤base N x := by
  have := h.hx; have := h.hn
  have := mul (show 0≤4*a-16 by omega) (show 0≤den N x by unfold den; omega)
  unfold prod base
  unfold den at *
  grind

theorem secant (l : Jump N M x a u) (ha : 4≤a)
    (hq : 14≤q) (eh : h=(2*q-27)*N+q-18) (hp : 0<h) :
    u*(q*(x+h)) ≥ (8*((27-q)*h-2*(2*q-27)*x))*(M*a) := by
  have hm := l.hm
  have hx := l.hx
  have nn := mul (show 0≤M by omega) (show 0≤a by omega)
  have pos := (prodLo l).2
  have hi := center l ha
  have ru := l.rule
  have hu : 0≤u+M*a := by
    apply Int.le_of_mul_le_mul_right _ pos
    rw [Int.zero_mul,ru]
    have := mul (sq N) nn
    grind
  have v := mul hu (show 0≤base N x-prod N x a by omega)
  have w := ridge l.hn (show 0≤x by omega) l.bound hq eh hp
  refine trans (j:=base N x) (i:=1900*N^2-base N x) (by omega) ?_ ?_
    (mul (by omega) (by omega)) nn
  · grind
  · exact w

theorem side (l : Jump N M x a u) (ha : 4≤a)
    (hq : 14≤q) (eh : h=(2*q-27)*N+q-18) (hp : 0<h)
    (pair : 0≤q*(x+h)-a*k) :
    k*u+16*M*(q*(x+h)-a*k) ≥ 8*M*((27-q)*h-2*(2*q-27)*x) := by
  have hx := l.hx; have hm := l.hm
  have := (prodLo l).2
  have low := (prodLo l).1
  have ma := mul (show 0≤M by omega) (show 0≤a by omega)
  have top : 0≤16*M*a-u := by
    apply Int.le_of_mul_le_mul_right _ (prodLo l).2
    have := mul ma (show 0≤17*prod N x a-1900*N^2 by have := sq N; grind)
    have := l.rule
    grind
  have := mul pair top
  have := secant l ha hq eh hp
  apply Int.le_of_mul_le_mul_left _ (show 0<a by omega)
  grind
end E612.Balance
