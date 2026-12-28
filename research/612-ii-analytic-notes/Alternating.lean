import Std
/-!
An alternating component at any positive ratio level.
The variables in the first lemmas are excesses, not widths.
No tables. Only the defining triple equations and integer signs are used.
-/
namespace E612.Alternating
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
variable {r d a b c x y z : Int}

-- A match across three positions is allowed to fail only at a large
-- intermediate low. With a bound on total mass its loss is at most one.
theorem jump (hr : 2 ≤ r) (h : r*(a-x) ≤ y-b-2)
    (m : y ≤ 2*r+2) (hb : 1 ≤ b) :
    (x<a → r+b+2≤y) ∧ a≤x+1 := by
  constructor
  · intro lt
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤a-x-1 by omega)
    grind
  · by_cases bad : x+2≤a
    · have := Int.mul_nonneg (show 0≤r by omega) (show 0≤a-x-2 by omega)
      grind
    omega

theorem equal (h : r*(a-x) ≤ y-b-2) (q : a=x) : b+2 ≤ y := by
  simp [q] at h
  omega

theorem three (hr : 2≤r) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c)
    (hx : 1≤x) (hy : 1≤y) (hz : 1≤z)
    (mass : a+b+c ≤ 2*r+4)
    (f : r*(a-z) ≤ y-b-2) (g : r*(b-x) ≤ y-a-2)
    (h : r*(c-y) ≤ z-b-2) :
    a+b+c ≤ x+y+z ∨ a+b ≤ y := by
  by_cases e : a+b+c ≤ x+y+z
  · exact .inl e
  right
  have A := jump hr f (by omega) hb
  have B := jump hr g (by omega) ha
  have C := jump hr h (by omega) hb
  have B0 := equal g
  omega

theorem two (hr : 2≤r) (ha : 1≤a) (hb : 1≤b)
    (hy : 1≤y)
    (f : r*(a-z) ≤ y-b-2) (g : r*(b-x) ≤ y-a-2) :
    a+b < x+y+z := by
  by_cases e : x+y+z ≤ a+b
  · have := Int.mul_nonneg (show 0≤r by omega) (show 0≤(a-z)+(b-x)-y by omega)
    have := Int.mul_nonneg (show 0≤r-2 by omega) (show 0≤y by omega)
    grind
  omega

theorem mass (hr : 2≤r) (hd : d ≤ (r-1)*(2*r+5)+5)
    (hx : 1≤x) (hb : 1≤b) (lt : x+y+z < a+b+c)
    (widths : r*(a+b+c)+3 ≤ d+y+z-b) :
    a+b+c ≤ 2*r+4 := by
  by_cases e : 2*r+5≤a+b+c
  · have := Int.mul_nonneg (show 0≤r-1 by omega)
        (show 0≤a+b+c-(2*r+5) by omega)
    grind
  omega

-- Use the six positions x, a, y, b, z, c, lower case for
-- excesses and upper case for widths. Interior highs are strict.
theorem across {A B X Y Z : Int} (eqA : X+A+Y=d+a) (eqY : A+Y+B=d+y)
    (eqB : Y+B+Z=d+b) (l : X<r*x) (p : r*a<A) (q : r*b<B) (t : Z<r*z) :
    r*(a-z)≤y-b-2 ∧ r*(b-x)≤y-a-2 := by
  rw [Int.mul_sub,Int.mul_sub]
  omega

theorem door {A B C X Y Z : Int}
    (hr : 2≤r) (hd : d≤2*r*r+3*r)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hx : 1≤x) (hy : 1≤y) (hz : 1≤z)
    (eqA : X+A+Y=d+a) (eqY : A+Y+B=d+y)
    (eqB : Y+B+Z=d+b) (eqZ : B+Z+C=d+z)
    (l : X<r*x) (m : Y<r*y) (t : Z<r*z) (p : r*a<A) (q : r*b<B) (s : r*c<C) :
    a+b+c ≤ x+y+z ∨ a+b ≤ y := by
  obtain ⟨f,g⟩ := across eqA eqY eqB l p q t
  have h : r*(c-y)≤z-b-2 := by rw [Int.mul_sub]; omega
  by_cases e : a+b+c ≤ x+y+z
  · exact .inl e
  have w : r*(a+b+c)+3 ≤ d+y+z-b := by rw [Int.mul_add,Int.mul_add]; omega
  have md : d ≤ (r-1)*(2*r+5)+5 := by grind
  exact three hr ha hb hc hx hy hz (mass hr md hx hb (by omega) w) f g h

abbrev Seq := Nat → Int
variable {H L A X : Seq} {k i n : Nat}
structure Chain (r d : Int) (H L A X : Seq) (k : Nat) : Prop where
  rank : 2≤r
  bound : d≤2*r*r+3*r
  hi : ∀ j, j<k → 1≤H j
  lo : ∀ j, j≤k → 1≤L j
  pos : ∀ j, j<k → r*H j<A j
  neg : ∀ j, j≤k → X j<r*L j
  odd : ∀ j, j<k → X j+A j+X (j+1)=d+H j
  even : ∀ j, j+1<k → A j+X (j+1)+A (j+1)=d+L (j+1)

def gain (H L : Seq) (i : Nat) : Nat → Int
  | 0 => -L i
  | n+1 => H i-L i+gain H L (i+1) n

theorem back (H L : Seq) (i n : Nat) :
    gain H L i (n+1)=gain H L i n+H (i+n)-L (i+n+1) := by
  induction n generalizing i with
  | zero => simp [gain]; omega
  | succ n ih =>
    change H i-L i+gain H L (i+1) (n+1)=H i-L i+gain H L (i+1) n+H (i+(n+1))-L (i+(n+1)+1)
    rw [ih (i+1), show i+1+n=i+(n+1) by omega]
    omega

theorem small (u : Chain r d H L A X k) (len : i+2≤k) :
    gain H L i 2 < 0 := by
  obtain ⟨f,g⟩ := across (u.odd i (by omega)) (u.even i (by omega))
    (u.odd (i+1) (by omega)) (u.neg i (by omega)) (u.pos i (by omega))
    (u.pos (i+1) (by omega)) (u.neg (i+2) len)
  have := two u.rank (u.hi i (by omega)) (u.hi (i+1) (by omega))
    (u.lo (i+1) (by omega)) f g
  simp only [gain,Nat.add_assoc,Nat.reduceAdd]
  omega

theorem front (u : Chain r d H L A X k) (len : i+3≤k) :
    H i+H (i+1)+H (i+2) ≤ L i+L (i+1)+L (i+2) ∨ H i+H (i+1)≤L (i+1) :=
  door u.rank u.bound (u.hi i (by omega)) (u.hi (i+1) (by omega)) (u.hi (i+2) (by omega))
    (u.lo i (by omega)) (u.lo (i+1) (by omega)) (u.lo (i+2) (by omega))
    (u.odd i (by omega)) (u.even i (by omega)) (u.odd (i+1) (by omega))
    (u.even (i+1) (by omega)) (u.neg i (by omega)) (u.neg (i+1) (by omega))
    (u.neg (i+2) (by omega)) (u.pos i (by omega)) (u.pos (i+1) (by omega))
    (u.pos (i+2) (by omega))

theorem rear (u : Chain r d H L A X k) (len : i+3≤k) :
    H (i+2)+H (i+1)+H i ≤ L (i+3)+L (i+2)+L (i+1) ∨ H (i+2)+H (i+1)≤L (i+2) :=
  door u.rank u.bound (u.hi (i+2) (by omega)) (u.hi (i+1) (by omega)) (u.hi i (by omega))
    (u.lo (i+3) len) (u.lo (i+2) (by omega)) (u.lo (i+1) (by omega))
    (by have := u.odd (i+2) (by omega); simp only [Nat.add_assoc,Nat.reduceAdd] at * <;> omega) (by have := u.even (i+1) (by omega); simp only [Nat.add_assoc,Nat.reduceAdd] at * <;> omega)
    (by have := u.odd (i+1) (by omega); simp only [Nat.add_assoc,Nat.reduceAdd] at * <;> omega) (by have := u.even i (by omega); omega)
    (u.neg (i+3) len) (u.neg (i+2) (by omega)) (u.neg (i+1) (by omega))
    (u.pos (i+2) (by omega)) (u.pos (i+1) (by omega)) (u.pos i (by omega))

theorem head (u : Chain r d H L A X k) (len : i+n≤k) (sur : 0<gain H L i n) :
    gain H L i n ≤ H i-L i-L (i+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => have := u.lo i (by omega); simp only [gain] at sur; omega
    | 1 => simp only [gain]; omega
    | 2 => have := small u len; omega
    | n+3 =>
      have left := u.lo (i+n+3) (by omega)
      have h := rear u (i:=i+n) (by omega)
      rw [back,back,back] at sur ⊢
      simp only [Nat.add_assoc,Nat.reduceAdd] at left h sur ⊢
      rcases h with h|h
      · have := ih n (by omega) (by omega) (by omega)
        omega
      · have w := ih (n+1) (by omega) (by omega) (by rw [back]; simp only [Nat.add_assoc] <;> omega)
        rw [back] at w
        simp only [Nat.add_assoc] at w
        omega

theorem trim (u : Chain r d H L A X k) (len : i+(n+3)≤k) (sur : 0<gain H L i (n+3)) :
    gain H L i (n+3) ≤ gain H L (i+3) n := by
  have h := head u len sur
  have h' := front u (i:=i) (by omega)
  have p := u.hi (i+1) (by omega)
  have l := u.lo i (by omega)
  rw [gain,gain,gain]
  simp only [Nat.add_assoc,Nat.reduceAdd]
  omega

theorem residue (u : Chain r d H L A X k) (len : i+n≤k) (sur : 0<gain H L i n) :
    n%3=1 ∧ ∀ j, 3*j<n → gain H L i n ≤ H (i+3*j)-L (i+3*j)-L (i+3*j+1) := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    match n with
    | 0 => have := u.lo i (by omega); simp only [gain] at sur; omega
    | 1 =>
      refine ⟨rfl,?_⟩
      intro j hj
      have : j=0 := by omega
      subst j
      exact head u len sur
    | 2 => have := small u len; omega
    | n+3 =>
      have t := trim u len sur
      obtain ⟨e,s⟩ := ih n (by omega) (i:=i+3) (by omega) (by omega)
      refine ⟨by omega,?_⟩
      intro j hj
      cases j with
      | zero => exact head u len sur
      | succ j =>
        have v := s j (by omega)
        rw [show i+3+3*j=i+3*(j+1) by omega] at v
        omega

theorem multipliers {t : Int} (hr : 2≤r) (ht : 0≤t) (h : 3*t≤2*r+3) :
    t*(3*r-1) ≤ 2*r*r+3*r := by
  have := Int.mul_nonneg (show 0≤r by omega) (show 0≤2*r+3-3*t by omega)
  grind
end E612.Alternating

