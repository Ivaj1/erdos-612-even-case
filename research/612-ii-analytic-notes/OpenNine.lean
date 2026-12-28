import ExactCut
/-! A fully integral two-sided criterion for intervals, t = 9. -/
namespace E612.Alternating
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

variable {r M : Int} {a u b g v : Seq} {i n : Nat}

def Checks (r : Int) (a u : Seq) :=
  ∀ j, ∃ m, Contact r (a j) (a (j+1)) (a (j+2)) (u j) (u (j+1)) (u (j+2)) m

theorem leftSafe (s : Line r (27*r-9) M a u b g v) (hr : 16≤r)
    (live : ∀ j, 1≤a j) (cc : Checks r a u)
    (hi : 0<b i) (cut : a (i+1)≥13*r+u i-26) : Safe b i := by
  have n := (adjacent s i).1 hi
  rw [s.width] at hi n
  obtain ⟨m,c⟩ := cc i
  have w := cutNine hr (live i) (live (i+2)) (s.hu i) (s.hu (i+1))
    (by omega) (s.triple i) c (by omega) cut
  unfold Safe
  rw [s.width,s.width,s.width]
  exact w

theorem rightSafe (s : Line r (27*r-9) M a u b g v) (hr : 16≤r)
    (live : ∀ j, 1≤a j) (cc : Checks r a u)
    (hi : 0<b (i+2)) (cut : a (i+1)≥13*r+u (i+2)-26) : Safe b i := by
  have e : 0<b (i+1+1) := hi
  have n := (adjacent s (i+1)).2 e
  rw [s.width] at hi n
  obtain ⟨m,c⟩ := cc i
  have c' : Contact r (a (i+2)) (a (i+1)) (a i) (u (i+2)) (u (i+1)) (u i) m := by
    unfold Contact at *
    omega
  have t : a (i+2)+a (i+1)+a i=27*r-9+u (i+1) := by have := s.triple i; omega
  have w := cutNine hr (live (i+2)) (live i) (s.hu (i+2)) (s.hu (i+1))
    (by omega) t c' (by omega) cut
  unfold Safe
  rw [s.width,s.width,s.width]
  unfold localNet at w
  omega

theorem twoCuts (s : Line r (27*r-9) M a u b g v) (hr : 16≤r)
    (live : ∀ j, 1≤a j) (cc : Checks r a u)
    (ix : 1≤i) (hn : 1≤n)
    (ok : ∀ j, i<j → j<i+n → b j≤v j)
    (L : 0<b i → a (i-1)+a i≤14*r+17)
    (R : 0<b (i+n) → a (i+n)+a (i+n+1)≤14*r+17) :
    total b i (n+1)≤0 := by
  apply openGap s ix hn ok
  · intro h
    have t := s.triple (i-1)
    rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at t
    apply leftSafe s hr live cc h
    have := L h
    omega
  intro h
  have t := s.triple (i+n-1)
  rw [show i+n-1+1=i+n by omega,show i+n-1+2=i+n+1 by omega] at t
  apply rightSafe s hr live cc
  · rw [show i+n-2+2=i+n by omega]; exact h
  rw [show i+n-2+1=i+n-1 by omega,show i+n-2+2=i+n by omega]
  have := R h
  omega

theorem positiveCenter {p q w x y z : Int} (hr : 16≤r) (hp : 1≤p) (hw : 1≤w)
    (l : 1≤z+p-q) (f : 1≤x+w-q) (tri : x+y+z=27*r-9+q)
    (hi : r*q<y) (pos : 0< x+y+z-r*(p+q+w)) :
    p+q+w≤27 := by
  by_cases u : 28≤p+q+w
  · have t := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤p+q+w-28 by omega)
    have j : r+10≤q := by grind
    have w1 := Int.mul_nonneg (show 0≤r by omega) (show 0≤q-(r+10) by omega)
    have w2 := Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤r-16 by omega)
    grind
  omega

theorem clear (s : Line r (27*r-9) M a u b g v) (hr : 16≤r) (live : ∀ j, 1≤a j)
    (ix : 1≤i) (m : 28≤u i+u (i+1)+u (i+2)) :
    b (i+1)≤v (i+1) := by
  by_cases h : b (i+1)≤0
  · rw [s.low (i+1) h]; omega
  rw [s.high i (by omega)]
  split
  · have l := s.triple (i-1)
    rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at l
    have t := s.triple i
    have t' := s.triple (i+1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at t'
    have := live (i-1)
    have := live (i+3)
    rw [s.width] at h
    rw [s.width,s.width,s.width]
    by_cases c : 0<a i+a (i+1)+a (i+2)-r*(u i+u (i+1)+u (i+2))
    · have := positiveCenter hr (s.hu i) (s.hu (i+2)) (by omega) (by omega) t (by omega) c
      omega
    rw [Int.mul_add,Int.mul_add] at c
    omega
  omega
end E612.Alternating

