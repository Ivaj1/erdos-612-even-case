import Bridge
namespace E612.Alternating
set_option maxHeartbeats 2700000
set_option linter.unusedVariables false
variable {r p q w x y z : Int}

theorem centralMass (hr : 16≤r) (hx : 1≤x) (hp : 1≤p) (hq : 1≤q)
    (tri : x+y+z=27*r-9+q) (left : x*q+p*y≤2*r*p*q) (right : z*q+w*y≤2*r*w*q)
    (dom : p+w≤q) :
    14≤q ∧ (p+q+w≤27 → r*q<y ∧ 0<x+y+z-r*(p+q+w)) := by
  have s : 0≤2*r*q-y := by
    by_cases a : 2*r*q<y
    · have := Int.mul_pos (show 0<p by omega) (show 0<y-2*r*q by omega)
      have := Int.mul_pos (show 0<x by omega) (show 0<q by omega)
      grind
    omega
  have t := Int.mul_nonneg (show 0≤q-(p+w) by omega) s
  have c : x+y+z≤2*r*q := by
    by_cases h : 2*r*q<x+y+z
    · have := Int.mul_pos (show 0<q by omega) (show 0<x+y+z-2*r*q by omega)
      grind
    omega
  have q14 : 14≤q := by
    by_cases u : q≤13
    · have := Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤13-q by omega)
      grind
    omega
  refine ⟨q14,?_⟩
  intro a
  have := Int.mul_nonneg (show 0≤r by omega) (show 0≤27-(p+q+w) by omega)
  have e : 0<x+y+z-r*(p+q+w) := by grind
  refine ⟨?_,e⟩
  by_cases v : y≤r*q
  · have := Int.mul_pos (show 0<q by omega) e
    have := Int.mul_nonneg (show 0≤q-p-w by omega) (show 0≤r*q-y by omega)
    grind
  omega

theorem critical {a u : Seq} {n : Nat} (h : Scalar r (27*r-9) n a u)
    (hr : 16≤r) (live : ∀ j, 1≤a j) (i : Nat) (ix : 1≤i) :
    0<charge r a u i ↔ 14≤u (i+1) ∧ u i+u (i+1)+u (i+2)≤27 := by
  have l := h.triple (i-1)
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at l
  have t := h.triple i
  have t' := h.triple (i+1)
  have p1 := h.pair i
  have p2 := h.pair (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at t' p2
  have L : a i*u (i+1)+u i*a (i+1)≤2*r*u i*u (i+1) := by grind
  have R : a (i+2)*u (i+1)+u (i+2)*a (i+1)≤2*r*u (i+2)*u (i+1) := by grind
  have g := centralMass hr (live i) (h.hu i) (h.hu (i+1)) t L R
  have := live (i-1)
  have := live (i+3)
  unfold charge bal
  constructor
  · split
    · rename_i e
      intro pos
      have z := positiveCenter hr (h.hu i) (h.hu (i+2)) (by omega) (by omega) t e.1
        (by rw [Int.mul_add,Int.mul_add]; omega)
      exact ⟨(g e.2).1,z⟩
    omega
  intro z
  have d : u i+u (i+2)≤u (i+1) := by omega
  obtain ⟨v,w⟩ := (g d).2 z.2
  rw [ite_eq_left ⟨v,d⟩]
  rw [Int.mul_add,Int.mul_add] at w
  omega
end E612.Alternating

