import Flow
/-!
Cyclic application, first part. All widths are indexed by Nat, with
periodicity imposed separately. b is width minus rank times excess.
The integer g represents a common positive multiple of b/u.
-/
namespace E612.Alternating
set_option maxHeartbeats 2100000
set_option linter.unusedVariables false
open scoped Classical

def total (v : Seq) (i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => v i + total v (i+1) n

theorem join (v : Seq) (i m n : Nat) :
    total v i (m+n)=total v i m+total v (i+m) n := by
  induction m generalizing i with
  | zero => simp [total]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega,total,ih,total,show i+1+m=i+(m+1) by omega]
    omega

structure Line (r d M : Int) (a u b g v : Seq) : Prop where
  hr : 2≤r
  hd : d≤2*r*r+3*r
  hm : 0<M
  hu : ∀ i, 0<u i
  width : ∀ i, b i = a i-r*u i
  triple : ∀ i, a i+a (i+1)+a (i+2)=d+u (i+1)
  prod : ∀ i, u i*g i=M*b i
  pair : ∀ i, g i+g (i+1)≤0
  low : ∀ i, b i≤0 → v i=b i
  high : ∀ i, 0<b (i+1) → v (i+1) = b (i+1) -
    (if u i+u (i+2)≤u (i+1) then b i+b (i+1)+b (i+2) else 0)

variable {r d M : Int} {a u b g v : Seq} {i n k : Nat}
theorem sign (s : Line r d M a u b g v) (j : Nat) : 0<b j ↔ 0<g j := by
  have p := s.prod j
  constructor
  · intro h
    have := Int.mul_pos s.hm h
    by_cases w : g j≤0
    · have := Int.mul_nonneg (Int.le_of_lt (s.hu j)) (show 0≤-g j by omega)
      grind
    omega
  intro h
  have := Int.mul_pos (s.hu j) h
  by_cases w : b j≤0
  · have := Int.mul_nonneg (Int.le_of_lt s.hm) (show 0≤-b j by omega)
    grind
  omega

theorem adjacent (s : Line r d M a u b g v) (j : Nat) :
    (0<b j → b (j+1)<0) ∧ (0<b (j+1) → b j<0) := by
  have p := s.pair j
  have neg (l : Nat) (h : g l<0) : b l<0 := by
    have w := Int.mul_pos (s.hu l) (show 0< -g l by omega)
    have := s.prod l
    by_cases t : 0≤b l
    · have := Int.mul_nonneg (Int.le_of_lt s.hm) t
      grind
    omega
  constructor
  · intro h
    have := (sign s j).mp h
    exact neg _ (by omega)
  intro h
  have := (sign s (j+1)).mp h
  exact neg _ (by omega)

def evenAt (v : Seq) (i j : Nat) := v (i+2*j)
def oddAt (v : Seq) (i j : Nat) := v (i+2*j+1)
def minusAt (v : Seq) (i j : Nat) := -v (i+2*j)

theorem scaleArc (s : Line r d M a u b g v) (i j n : Nat)
    (l : ∀ t, j≤t → t≤j+n → b (i+2*t)<0)
    (p : ∀ t, j≤t → t<j+n → 0<b (i+2*t+1)) :
    M*total v (i+2*j) (2*n+1) =
    gain (wt (oddAt u i) (oddAt g i)) (wt (evenAt u i) (minusAt g i)) j n -
      bonus (oddAt u i) (evenAt u i) (oddAt g i) (minusAt g i) j n := by
  induction n generalizing j with
  | zero =>
    have q := s.low (i+2*j) (by have := l j (by omega) (by omega); omega)
    have := s.prod (i+2*j)
    simp only [total,gain,bonus,wt,evenAt,minusAt,q]
    grind
  | succ n ih =>
    have a0 := s.low (i+2*j) (by have := l j (by omega) (by omega); omega)
    have a1 := s.high (i+2*j) (p j (by omega) (by omega))
    have t := ih (j+1) (by intros h x y; exact l h (by omega) (by omega))
      (by intros h x y; exact p h (by omega) (by omega))
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,total,total,
      show i+2*j+1+1=i+2*(j+1) by omega,Int.mul_add, Int.mul_add,t,gain,bonus,a0,a1]
    have v0 := s.prod (i+2*j)
    have v1 := s.prod (i+2*j+1)
    have v2 := s.prod (i+2*j+2)
    simp only [wt,evenAt,oddAt,minusAt,peak,show i+2*(j+1)=i+2*j+2 by omega]
    by_cases e : u (i+2*j)+u (i+2*j+2)≤u (i+2*j+1)
    · simp only [e,ite_true]
      grind
    simp only [e,ite_false]
    grind

theorem arc (s : Line r d M a u b g v)
    (l : ∀ t, t≤k → b (i+2*t)<0)
    (p : ∀ t, t<k → 0<b (i+2*t+1)) :
    total v i (2*k+1)≤0 := by
  have path : Chain r d (oddAt u i) (evenAt u i) (oddAt a i) (evenAt a i) k := by
    refine ⟨s.hr,s.hd,fun j _ => s.hu _,fun j _ => s.hu _,?_,?_,?_,?_⟩
    · intro j h
      have := p j h
      rw [s.width] at this
      unfold oddAt
      omega
    · intro j h
      have := l j h
      rw [s.width] at this
      unfold evenAt
      omega
    · intro j _
      unfold oddAt evenAt
      rw [show i+2*(j+1)=i+2*j+2 by omega]
      exact s.triple _
    · intro j _
      unfold oddAt evenAt
      rw [show i+2*(j+1)=i+2*j+1+1 by omega]
      exact s.triple _
  have lo (j) (h : j≤k) : 0≤minusAt g i j := by
    have := sign s (i+2*j)
    have := l j h
    unfold minusAt
    omega
  have hi (j) (h : j<k) : 0≤oddAt g i j ∧ oddAt g i j≤minusAt g i j ∧
      oddAt g i j≤minusAt g i (j+1) := by
    have := (sign s _).mp (p j h)
    have := s.pair (i+2*j)
    have := s.pair (i+2*j+1)
    unfold oddAt minusAt
    rw [show i+2*(j+1)=i+2*j+1+1 by omega]
    omega
  have c := signed path lo hi
  have t := scaleArc s i 0 k (by intros; exact l _ (by omega)) (by intros; exact p _ (by omega))
  simp only [Nat.mul_zero,Nat.add_zero] at t
  by_cases w : 0<total v i (2*k+1)
  · have := Int.mul_pos s.hm w; omega
  omega

theorem interval (s : Line r d M a u b g v)
    (x : b i≤0) (y : b (i+n)≤0) : total v i (n+1)≤0 := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases h : ∃ j, j<n ∧ b (i+j)≤0 ∧ b (i+j+1)≤0
    · obtain ⟨j,l,p,q⟩ := h
      have h0 := ih j l (i:=i) x p
      have h1 := ih (n-(j+1)) (by omega) (i:=i+j+1) q
        (by rw [show i+j+1+(n-(j+1))=i+n by omega]; exact y)
      rw [show n+1=j+1+(n-(j+1)+1) by omega,join,show i+(j+1)=i+j+1 by omega]
      omega
    by_cases e : n=0
    · subst n; simp [total,s.low i x]; omega
    have next (j : Nat) (l : j<n) (q : b (i+j)≤0) : 0<b (i+j+1) :=
      Int.not_le.mp (fun a => h ⟨j,l,q,a⟩)
    have ev (j : Nat) (l : 2*j≤n) : b (i+2*j)≤0 := by
      induction j with
      | zero => simpa using x
      | succ j ih =>
        have z := (adjacent s (i+2*j+1)).1 (next (2*j) (by omega) (ih (by omega)))
        rw [show i+2*(j+1)=i+2*j+1+1 by omega]
        omega
    have od (j : Nat) (l : 2*j<n) : 0<b (i+2*j+1) := next _ l (ev _ (by omega))
    have ne : n=2*(n/2) := by
      by_cases q : n=2*(n/2)
      · exact q
      have v := od (n/2) (by omega)
      rw [show i+2*(n/2)+1=i+n by omega] at v
      omega
    have ev' (j : Nat) (l : j≤n/2) : b (i+2*j)<0 := by
      by_cases w : 2*j<n
      · exact (adjacent s (i+2*j)).2 (od j w)
      have q := (adjacent s (i+2*(j-1)+1)).1 (od (j-1) (by omega))
      rw [show i+2*(j-1)+1+1=i+2*j by omega] at q
      exact q
    have c := arc s ev' (by intro j l; exact od j (by omega))
    rw [←ne] at c
    exact c
end E612.Alternating
