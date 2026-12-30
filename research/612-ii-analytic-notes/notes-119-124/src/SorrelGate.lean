import SorrelAudit
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

structure Gate (T r L x y z R p q w : Int) : Prop where
  hr : 16≤r
  ht : T=8 ∨ T=9
  hl : 1≤L
  hx : 1≤x
  hz : 1≤z
  he : 1≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  lo : L=z+p-q
  hi : R=x+w-q
  t : x+y+z=3*T*r-T+q
  e : q*x+p*y≤2*r*p*q
  f : q*z+w*y≤2*r*w*q
  start : 2*(x+L)<3*T*r-T
  edge : 2*(z+R)<3*T*r-T

theorem Gate.rev (s : Gate T r L x y z R p q w) : Gate T r R z y x L w q p := by
  refine ⟨s.hr,s.ht,s.he,s.hz,s.hx,s.hl,s.hw,s.hq,s.hp,s.hi,s.lo,?_,s.f,s.e,?_,?_⟩
  all_goals have :=s.t;have :=s.start;have :=s.edge;omega

theorem takeGate (ht : T=8 ∨ T=9) (s : Word T r a u) (i : Nat) (h : mark T r a i)
    (j : mark T r a (i+3)) :
    Gate T r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))
      (u (i+1)) (u (i+2)) (u (i+3)) := by
  have f:=s.triple i;have g:=s.triple (i+1);have k:=s.triple (i+2)
  have b:=Harbor.pair s i;have c:=Harbor.pair s (i+1)
  unfold mark lit at h j
  simp only [Nat.add_assoc,Nat.reduceAdd] at f g k j c
  exact ⟨s.hr,ht,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),by omega,by omega,
    by omega,b,by grind,by omega,by omega⟩

def rank8 (q m : Int) :=
  6≤q ∧ (m≤6 → 9≤q) ∧ (m≤2 → 10≤q) ∧ (m≤1 → 11≤q) ∧ (m≤0 → 13≤q)

theorem eight (s : Gate 8 r L x y z R p q w) : rank8 q (p+q+w-24) := by
  have hr:=s.hr;have hq:=s.hq;have hp:=s.hp
  have v : 24*r-6≤2*y := by have :=s.t;have :=s.lo;have :=s.start;omega
  have a : 1≤2*r*q-y := by
    by_cases d : 2*r*q-y≤0
    · have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤y-2*r*q by omega)
      have :=Int.mul_pos hq (show 0<x by have :=s.hx;omega)
      have e:=s.e;grind
    omega
  have low : 6≤q := by
    by_cases d : q≤5
    · have :=Int.mul_le_mul_of_nonneg_left d (show 0≤r by omega)
      grind
    omega
  have add : q*(24*r-8+q-y)≤(p+w)*(2*r*q-y) := by
    have t:=s.t;have :=s.e;have :=s.f;rw [show 24*r-8+q-y=x+z by omega];grind
  have test (j : Int) (z0 : p+q+w≤j) :
      2*q*((24-2*q)*r+q-8) ≤ (j-2*q)*((4*q-24)*r+6) ∨ j≤2*q := by
    by_cases h : j≤2*q
    · exact .inr h
    have :=Int.mul_le_mul_of_nonneg_right (show p+w≤j-q by omega) (show 0≤2*r*q-y by omega)
    have :=Int.mul_nonneg (show 0≤j-2*q by omega) (show 0≤2*y-24*r+6 by omega)
    left;grind
  unfold rank8
  refine ⟨low,?_,?_,?_,?_⟩
  · intro h
    have b:=test 30 (by omega)
    by_cases d : 9≤q
    · exact d
    have t : q=6 ∨ q=7 ∨ q=8 := by omega
    rcases t with rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 26 (by omega)
    by_cases d : 10≤q
    · exact d
    have t : q=6 ∨ q=7 ∨ q=8 ∨ q=9 := by omega
    rcases t with rfl|rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 25 (by omega)
    by_cases d : 11≤q
    · exact d
    have t : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 24 (by omega)
    by_cases d : 13≤q
    · exact d
    have z : q≠12 := by
      intro u
      have :=Int.mul_le_mul_of_nonneg_right (show p+w≤q by omega) (show 0≤2*r*q-y by omega)
      rw [u] at add
      grind
    have t : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
def rank9 (q m : Int) :=
  7≤q ∧ (m≤4 → 9≤q) ∧ (m≤3 → 10≤q) ∧ (m≤2 → 11≤q) ∧
  (m≤1 → 12≤q) ∧ (m≤0 → 14≤q)

theorem nine (s : Gate 9 r L x y z R p q w) : rank9 q (p+q+w-27) := by
  have hr:=s.hr;have hq:=s.hq;have hp:=s.hp
  have v : 27*r-6≤2*y := by have :=s.t;have :=s.lo;have :=s.start;omega
  have a : 1≤2*r*q-y := by
    by_cases d : 2*r*q-y≤0
    · have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤y-2*r*q by omega)
      have :=Int.mul_pos hq (show 0<x by have :=s.hx;omega)
      have e:=s.e;grind
    omega
  have low : 7≤q := by
    by_cases d : q≤6
    · have :=Int.mul_le_mul_of_nonneg_left d (show 0≤r by omega)
      grind
    omega
  have add : q*(27*r-9+q-y)≤(p+w)*(2*r*q-y) := by
    have t:=s.t;have :=s.e;have :=s.f;rw [show 27*r-9+q-y=x+z by omega];grind
  have test (j : Int) (z0 : p+q+w≤j) :
      2*q*((27-2*q)*r+q-9) ≤ (j-2*q)*((4*q-27)*r+6) ∨ j≤2*q := by
    by_cases h : j≤2*q
    · exact .inr h
    have :=Int.mul_le_mul_of_nonneg_right (show p+w≤j-q by omega) (show 0≤2*r*q-y by omega)
    have :=Int.mul_nonneg (show 0≤j-2*q by omega) (show 0≤2*y-27*r+6 by omega)
    left;grind
  unfold rank9
  refine ⟨low,?_,?_,?_,?_,?_⟩
  · intro h
    have b:=test 31 (by omega)
    by_cases d : 9≤q
    · exact d
    have t : q=7 ∨ q=8 := by omega
    rcases t with rfl|rfl <;> omega
  · intro h
    have b:=test 30 (by omega)
    by_cases d : 10≤q
    · exact d
    have t : q=7 ∨ q=8 ∨ q=9 := by omega
    rcases t with rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 29 (by omega)
    by_cases d : 11≤q
    · exact d
    have t : q=7 ∨ q=8 ∨ q=9 ∨ q=10 := by omega
    rcases t with rfl|rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 28 (by omega)
    by_cases d : 12≤q
    · exact d
    have t : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 27 (by omega)
    by_cases d : 14≤q
    · exact d
    have t : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
end E612.Sorrel
