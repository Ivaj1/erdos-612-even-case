import Circle
/-! Open gaps after deleting blocks. The widths next to a cut give
a sufficient condition even when a retained endpoint is positive.
The internal positions may have any signed contributions. -/
namespace E612.Alternating
set_option maxHeartbeats 1700000
set_option linter.unusedVariables false
variable {r d M y x z p q w T : Int} {a u b g v : Seq} {i n : Nat}

-- An unsafe low would require y below both of these affine bounds.
def threshold (r d T : Int) : Prop :=
  ∀ q : Int, 1≤q → r*q≤T ∨ d+q-r*(q+1)-2<T

theorem thresholdOdd (t : Int) (hr : 2≤r) (e : 3*t=2*p+1) (large : p≤r+t) :
    threshold r (t*(3*r-1)) (p*r) := by
  intro q _
  by_cases h : q≤p
  · left
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤p-q by omega)
    grind
  right
  have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤q-p-1 by omega)
  have := congrArg (fun x => r*x) e
  grind

theorem thresholdEven (t : Int) (hr : 2≤r) (e : 3*t=2*p) (large : 2≤t) :
    threshold r (t*(3*r-1)) ((p-1)*r+p-t-1) := by
  intro q _
  by_cases h : q<p
  · left
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤p-1-q by omega)
    grind
  right
  have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤q-p by omega)
  have := congrArg (fun x => r*x) e
  grind

theorem cap (hr : 2≤r) (hq : 1≤q) (ht : threshold r d T)
    (t : T≤y) (neg : y<r*q) (e : x+y+z=d+q)
    (sx : r*p+1≤x) (sz : r*w+1≤z) : p+w≤q := by
  have a := ht q hq
  by_cases h : q+1≤p+w
  · have := Int.mul_nonneg (show 0≤r by omega) (show 0≤p+w-(q+1) by omega)
    grind
  omega

def Safe (b : Seq) (i : Nat) := max 0 (b i)+b (i+1)+max 0 (b (i+2))≤0

theorem save (s : Line r d M a u b g v) (live : ∀ j, 1≤a j) (ht : threshold r d T)
    (h : T≤a (i+1)) (neg : b (i+1)<0) : Safe b i := by
  have a1 := s.width (i+1)
  have gn : g (i+1)<0 := by
    have w := s.prod (i+1)
    have := Int.mul_pos s.hm (show 0< -b (i+1) by omega)
    by_cases e : 0≤g (i+1)
    · have := Int.mul_nonneg (Int.le_of_lt (s.hu (i+1))) e
      grind
    omega
  have edge (j : Nat) (h : g j+g (i+1)≤0) :
      M*max 0 (b j) ≤ -(if 0<b j then u j else 0)*g (i+1) := by
    have := s.prod j
    by_cases p : 0<b j
    · rw [ite_eq_left p, show max 0 (b j)=b j by omega]
      have := Int.mul_nonneg (Int.le_of_lt (s.hu j)) (show 0≤ -g j-g (i+1) by omega)
      grind
    rw [ite_eq_right p,show max 0 (b j)=0 by omega]
    simp
  have width (j : Nat) : r*(if 0<b j then u j else 0)+1≤a j := by
    have := s.width j
    have := live j
    split
    · omega
    simp only [Int.mul_zero]; omega
  have c := cap s.hr (s.hu (i+1)) ht h (by omega) (s.triple i) (width i) (width (i+2))
  have e := Int.mul_nonneg (Int.sub_nonneg_of_le c) (show 0≤-g (i+1) by omega)
  have := edge i (s.pair i)
  have := edge (i+2) (by have h := s.pair (i+1); rw [Int.add_comm]; exact h)
  have := s.prod (i+1)
  unfold Safe
  by_cases bad : 0<max 0 (b i)+b (i+1)+max 0 (b (i+2))
  · have := Int.mul_pos s.hm bad
    grind
  omega

theorem totalMono (x y : Seq) (p : ∀ j, i≤j → j<i+n → x j≤y j) :
    total x i n≤total y i n := by
  induction n generalizing i with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Int.add_le_add (p i (by omega) (by omega)) (ih (i:=i+1) (by intros; apply p <;> omega))

theorem closedGap (s : Line r d M a u b g v)
    (ok : ∀ j, i<j → j<i+n → b j≤v j) (x : b i≤0) (y : b (i+n)≤0) :
    total b i (n+1)≤0 := by
  have h := interval s x y
  have w : ∀ j, i≤j → j<i+(n+1) → b j≤v j := by
    intro j e f
    by_cases a : j=i
    · subst j; exact Int.le_of_eq (s.low i x).symm
    by_cases c : j=i+n
    · subst j; exact Int.le_of_eq (s.low _ y).symm
    exact ok j (by omega) (by omega)
  exact Int.le_trans (totalMono b v w) h

theorem rightGap (s : Line r d M a u b g v) (ix : 1≤i)
    (ok : ∀ j, i<j → j<i+n → b j≤v j)
    (x : b i≤0) (R : 0<b (i+n) → Safe b (i+n-2)) :
    total b i (n+1)≤0 := by
  by_cases q : b (i+n)≤0
  · exact closedGap s ok x q
  have p := R (by omega)
  unfold Safe at p
  match n with
  | 0 => simp at q; omega
  | 1 =>
    rw [show i+1-2+1=i by omega,show i+1-2+2=i+1 by omega] at p
    simp only [total,Int.add_zero]
    omega
  | 2 =>
    rw [show i+2-2=i by omega] at p
    simp only [total,Int.add_zero,Nat.add_assoc,Nat.reduceAdd]
    omega
  | n+3 =>
    rw [show i+(n+3)-2=i+n+1 by omega] at p
    by_cases w : b (i+n+1)≤0
    · have h := closedGap s (n:=n+1) (by intros; apply ok <;> omega) x
        (by rw [show i+(n+1)=i+n+1 by omega]; exact w)
      rw [show n+3+1=n+1+1+2 by omega,join,show i+(n+1+1)=i+n+1+1 by omega]
      simp only [total,Int.add_zero] at h ⊢
      rw [show i+n+1+1+1=i+n+1+2 by omega]
      omega
    have e := (adjacent s (i+n)).2 (by omega)
    have h := closedGap s (n:=n) (by intros; apply ok <;> omega) x (by omega)
    rw [show n+3+1=n+1+3 by omega,join,show i+(n+1)=i+n+1 by omega]
    simp only [total,Int.add_zero] at h ⊢
    rw [show i+n+1+1+1=i+n+1+2 by omega]
    omega

theorem openGap (s : Line r d M a u b g v) (ix : 1≤i) (hn : 1≤n)
    (ok : ∀ j, i<j → j<i+n → b j≤v j)
    (L : 0<b i → Safe b i) (R : 0<b (i+n) → Safe b (i+n-2)) :
    total b i (n+1)≤0 := by
  by_cases p : b i≤0
  · exact rightGap s ix ok p R
  have w := L (by omega)
  unfold Safe at w
  match n with
  | 0 => omega
  | 1 => simp only [total,Int.add_zero]; omega
  | 2 => simp only [total,Int.add_zero,Nat.add_assoc,Nat.reduceAdd]; omega
  | n+3 =>
    by_cases q : b (i+2)≤0
    · have h := rightGap s (i:=i+2) (n:=n+1) (by omega) (by intros; apply ok <;> omega)
        q (by rw [show i+2+(n+1)=i+(n+3) by omega]; exact R)
      rw [total,total,show i+1+1=i+2 by omega]
      rw [show n+1+1=n+2 by omega] at h
      omega
    have e := (adjacent s (i+2)).1 (by omega)
    have h := rightGap s (i:=i+3) (n:=n) (by omega) (by intros; apply ok <;> omega)
      (by exact Int.le_of_lt e) (by rw [show i+3+n=i+(n+3) by omega]; exact R)
    rw [total,total,total,show i+1+1=i+2 by omega,show i+2+1=i+3 by omega]
    omega

theorem wideGap (s : Line r d M a u b g v) (live : ∀ j, 1≤a j)
    (ht : threshold r d T) (ix : 1≤i) (hn : 1≤n)
    (ok : ∀ j, i<j → j<i+n → b j≤v j)
    (L : 0<b i → T≤a (i+1)) (R : 0<b (i+n) → T≤a (i+n-1)) :
    total b i (n+1)≤0 := by
  apply openGap s ix hn ok
  · intro h
    exact save s live ht (L h) ((adjacent s i).1 h)
  intro h
  apply save s live ht
  · rw [show i+n-2+1=i+n-1 by omega]; exact R h
  rw [show i+n-2+1=i+n-1 by omega]
  exact (adjacent s (i+n-1)).2 (by rw [show i+n-1+1=i+n by omega]; exact h)
end E612.Alternating
