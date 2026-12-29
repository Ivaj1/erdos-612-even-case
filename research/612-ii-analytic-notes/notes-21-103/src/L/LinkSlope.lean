import LinkBank
namespace E612.Link
open Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g α β : Nat → Rat}



theorem low (hr : 16≤r) (hx : 1≤x) (hz : 1≤z) (ht : x+y+z=27*r-9+q)
    (hp : 1≤p) (hq : 1≤q) (hw : 1≤w) (h : 13*r<y)
    (a : q*x+p*y≤2*r*p*q) (b : q*z+w*y≤2*r*q*w) :
    7≤q ∧ (q=7 → 99≤p+w) ∧ (q=8 → 38≤p+w) ∧ (q=9 → 26≤p+w) ∧ (q=10 → 21≤p+w) ∧ (q=11 → 18≤p+w) ∧ (q=12 → 16≤p+w) ∧ (q=13 → 15≤p+w) := by
  have u : 0≤2*r*q-y := by
    by_cases k : 2*r*q<y
    · have := Int.mul_pos hp (show 0<y-2*r*q by omega)
      have := Int.mul_pos hq hx;grind
    omega
  have m : 7≤q := by
    by_cases v : q≤6
    · have := Int.mul_le_mul_of_nonneg_left v (show 0≤2*r by omega);omega
    omega
  have bound (c : Int) (v : p+w≤c) : q*(x+z)≤c*(2*r*q-y) := by
    have := Int.mul_nonneg (show 0≤c-p-w by omega) u
    grind
  refine ⟨m,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    by_cases g : p+w≤98
    · have := bound 98 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤37
    · have := bound 37 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤25
    · have := bound 25 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤20
    · have := bound 20 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤17
    · have := bound 17 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤15
    · have := bound 15 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤14
    · have := bound 14 g;omega
    omega


theorem slope (hr : 16≤r) (hx : 1≤x) (hz : 1≤z) (ht : x+y+z=27*r-9+q)
    (hp : 1≤p) (hq : 1≤q) (hw : 1≤w) (h : 13*r<y)
    (a : q*x+p*y≤2*r*p*q) (b : q*z+w*y≤2*r*q*w) :
    31≤9*(p+q+w-27)-5*(p+w-2*q) := by
  have := low hr hx hz ht hp hq hw h a b
  omega

def delta (a : Harbor.Seq) (i : Nat) := a (i+1)-a i

theorem localCost (s : Word 9 r a u) (i : Nat) (m : chooseMark r a i) :
    31*(3*r-1)+(15*r+4)*(delta a (i+3)-delta a i)
      ≤27*cost 9 r (u (i+1)) (u (i+2)) (u (i+3)) := by
  have t := s.triple i
  have b := s.triple (i+1)
  have c := s.triple (i+2)
  have j := Harbor.pair s i
  have k := Harbor.pair s (i+1)
  have h := s.hu i
  have hr := s.hr
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c k
  unfold chooseMark sector at m
  have v := slope (p:=u (i+1)) (q:=u (i+2)) (w:=u (i+3)) (x:=a (i+1))
      (y:=a (i+2)) (z:=a (i+3)) hr (s.ha _) (s.ha _) (by omega) (s.hu i)
      (s.hu (i+1)) (s.hu (i+2)) (by omega) j (by grind)
  have d : delta a (i+3)-delta a i=u (i+1)+u (i+3)-2*u (i+2) := by
    unfold delta;simp only [Nat.add_assoc,Nat.reduceAdd];omega
  rw [d]
  have := Int.mul_le_mul_of_nonneg_left v (show 0≤3*r-1 by omega)
  unfold cost;grind

end E612.Link
