import Halves
/-! Integer two-sided discharging. A scaled local reserve is denoted by W.
Only free low vertices can retain it. At these vertices either neighbour
may be served, but the allocations have a single common upper bound. -/
namespace E612.Discharge
open HalfCore
open scoped Classical
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r d M : Int} {a u b g v W : Seq} {i j k n : Nat}

def chosen (b u : Seq) (l : Nat) : Prop := 0<b (l+1) ∧ u l+u (l+2)≤u (l+1)
def rebate (M : Int) (v W : Seq) (i : Nat) := 2*M*v i+W i

structure Account (r d M : Int) (a u b g v W : Seq) : Prop extends Line r d M a u b g v where
  ct : Checks r a u
  highZero : ∀ j, 0<b j → W j=0
  reserved : ∀ j, chosen b u j → W j=0 ∧ W (j+2)=0
  budget : ∀ j, 1≤j → b j≤0 → ∀ l h : Int, 0≤l → 0≤h →
    l≤2*u (j-1) → h≤2*u (j+1) → l+h≤2*u j-1 →
    l*g (j-1)+h*g (j+1)+W j≤ -(2*M*b j)

theorem path (s : Account r d M a u b g v W)
    (l : ∀ x, x≤k → b (i+2*x)<0)
    (p : ∀ x, x<k → 0<b (i+2*x+1)) :
    Exact r d (oddAt u i) (evenAt u i) (oddAt a i) (evenAt a i) k := by
  constructor
  · refine ⟨s.hr,fun j _ => s.hu _,fun j _ => s.hu _,?_,?_,?_,?_⟩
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
  intro j h
  obtain ⟨m,e⟩ := s.ct (i+2*j)
  have v := p j h
  rw [s.width] at v
  unfold oddAt evenAt
  rw [show i+2*(j+1)=i+2*j+2 by omega]
  refine ⟨exactSide (s.hu _) e (by omega),?_⟩
  apply exactSide (s.hu _) (B:=a (i+2*j+1)) (m:=m) (Z:=a (i+2*j)) (z:=u (i+2*j)) _ (by omega)
  obtain ⟨m0,m1,m2,z⟩ := e
  exact ⟨m0,m1,m2,by omega⟩

theorem noRebate (s : Account r d M a u b g v W)
    (p : ∀ x, x<k → 0<b (i+2*x+1)) (h : j≤k)
    (u0 : taken k (oddAt u i) (evenAt u i) j) : W (i+2*j)=0 := by
  have hit (m : Nat) (lt : m<k) (t : peak (oddAt u i) (evenAt u i) m) :
      chosen b u (i+2*m) := by
    refine ⟨p m lt,?_⟩
    unfold peak oddAt evenAt at t
    rw [show i+2*(m+1)=i+2*m+2 by omega] at t
    exact t
  rcases u0 with ⟨lt,v⟩|⟨lt,v⟩
  · have e := (s.reserved _ (hit (j-1) (by omega) v)).2
    rw [show i+2*(j-1)+2=i+2*j by omega] at e
    exact e
  exact (s.reserved _ (hit j lt v)).1

theorem storeLow (s : Account r d M a u b g v W) (ix : 1≤i)
    (l : ∀ x, x≤k → b (i+2*x)<0)
    (p : ∀ x, x<k → 0<b (i+2*x+1)) (h : j≤k)
    (L R : Int) (hl : 0≤L) (hr : 0≤R) (bl : L≤2*u (i+2*j-1))
    (br : R≤2*u (i+2*j+1))
    (cap : L+R≤avail k (oddAt u i) (evenAt u i) j) :
    L*g (i+2*j-1)+R*g (i+2*j+1)+W (i+2*j) ≤
      2*wt (room k (oddAt u i) (evenAt u i)) (minusAt g i) j := by
  unfold avail at cap
  unfold wt room minusAt
  by_cases e : taken k (oddAt u i) (evenAt u i) j
  · rw [ite_eq_left e] at cap ⊢
    rw [noRebate s p h e,show L=0 by omega,show R=0 by omega]
    simp
  rw [ite_eq_right e] at cap ⊢
  have z := l j h
  have d := s.budget _ (by omega : 1≤i+2*j) (by omega) L R hl hr bl br cap
  have w := s.prod (i+2*j)
  unfold evenAt
  grind

noncomputable abbrev owes (u : Seq) (i : Nat) := req (oddAt u i) (evenAt u i)
noncomputable abbrev stock (u : Seq) (i k : Nat) := avail k (oddAt u i) (evenAt u i)
noncomputable abbrev incoming (u : Seq) (i k : Nat) := carry (owes u i) (stock u i k)

theorem bounds (s : Account r d M a u b g v W) (l : ∀ x, x≤k → b (i+2*x)<0) (p : ∀ x, x<k → 0<b (i+2*x+1))
    (h : j≤k) :
    0≤incoming u i k j ∧ incoming u i k j≤2*u (i+2*j-1) := by
  cases j with
  | zero =>
    unfold incoming
    rw [carry]
    have := s.hu (i+2*0-1)
    omega
  | succ j =>
    have c := supply (path s l p) (i:=j) (by omega)
    unfold incoming owes stock
    rw [carry,show i+2*(j+1)-1=i+2*j+1 by omega]
    have v : req (oddAt u i) (evenAt u i) j≤2*u (i+2*j+1) := by
      have h' := s.hu (i+2*j+1)
      unfold req
      split
      · omega
      exact Int.le_refl _
    have := s.hu (i+2*j+1)
    omega
end E612.Discharge
