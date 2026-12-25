import Odd.HexClaim

/-! Bounded corrections to an integer height of period 3rt. The
verifier only inspects a finite set of entries. It imposes no formula
on the height and makes no hypothesis about how it was generated. -/
namespace E612.Odd.Catalog
open Finset Scalar
structure Data where
  U : ℕ
  K : ℕ
  L : ℕ
  H : ℕ → ℕ → ℕ
  G : ℕ → ℕ → ℕ → ℕ

variable {r t x y z w u : ℕ} {A : Data}

def period (r t : ℕ) := 3*r*t
def degree (r t : ℕ) := t*(3*r-1)
def side (A : Data) (r t : ℕ) := degree r t + A.U
def base (A : Data) (r t x y : ℕ) := A.H (x%period r t) (y%period r t)
def bonus (A : Data) (r t x y u : ℕ) :=
  if x+y ≤ side A r t then A.G x y (min u A.U) else 0
def pot (A : Data) (r t x y u : ℕ) := base A r t x y + bonus A r t x y u

def ceiling (r x y w : ℕ) :=
  let b := 2*r*w-y
  (x*w+b-1)/b

def Torus (A : Data) (r t : ℕ) : Prop :=
  ∀ i j : Fin (period r t),
    A.H i j = A.H j ((2*period r t-i.val-j.val)%period r t) ∧
    A.H i j + A.L ≤ A.H i ((j.val+1)%period r t) + A.K

def Bounds (A : Data) (r t : ℕ) : Prop :=
  ∀ x y : Fin (side A r t+1), 0 < x.val → 0 < y.val → x.val+y.val ≤ side A r t →
    A.G x y 1 ≤ (A.U-t)*A.L ∧ A.G x y A.U = 0 ∧
      ∀ u : Fin A.U, 0 < u.val → A.G x y (u.val+1) ≤ A.G x y u

def Edges (A : Data) (r t : ℕ) : Prop :=
  ∀ x y : Fin (side A r t), 0 < x.val → 0 < y.val → x.val+y.val < side A r t →
    ∀ w : Fin A.U, 0 < w.val → x.val+y.val < degree r t + w.val → y.val < 2*r*w.val →
      base A r t x y + A.G x y (min (ceiling r x y w) A.U) + A.K*t ≤
      base A r t y (degree r t + w.val - (x.val+y.val)) +
        A.G y (degree r t + w.val - (x.val+y.val)) w + A.K*w.val

def Valid (A : Data) (r t : ℕ) : Prop :=
  0 < A.K ∧ 0 < A.L ∧ t < A.U ∧ Torus A r t ∧ Bounds A r t ∧ Edges A r t

set_option synthInstance.maxSize 4096 in
instance (A : Data) (r t : ℕ) : Decidable (Valid A r t) := by
  unfold Valid Torus Bounds Edges
  infer_instance

private theorem short (hr : 2 ≤ r) : degree r t+t=period r t := by
  rw [degree,period,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ 3*r by omega),Nat.mul_comm]

theorem price (ok : Torus A r t) (hT : 0 < period r t) (x y v : ℕ) :
    base A r t x y + A.L*v ≤ base A r t x (y+v) + A.K*v := by
  induction v with
  | zero => simp
  | succ v ih =>
    have h := (ok ⟨x%_,Nat.mod_lt _ hT⟩ ⟨(y+v)%_,Nat.mod_lt _ hT⟩).2
    dsimp only at h
    rw [Nat.mod_add_mod] at h
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_succ,Nat.succ_eq_add_one]
    unfold base at *
    omega

theorem turn (ok : Torus A r t) (hT : 0 < period r t)
    (eq : x+y+z=period r t+u) :
    ∃ b, base A r t x y = base A r t y b ∧ base A r t y (b+u) = base A r t y z := by
  let T := period r t
  let b := 2*T-x%T-y%T
  have h := (ok ⟨x%_,Nat.mod_lt _ hT⟩ ⟨y%_,Nat.mod_lt _ hT⟩).1
  refine ⟨b,h,?_⟩
  have e : x%T+y%T+(b+u) = 2*T+u := by
    have := Nat.mod_lt x hT
    have := Nat.mod_lt y hT
    unfold b T at *
    omega
  have m : z ≡ b+u [MOD T] := by
    have pair : x+y ≡ x%T+y%T [MOD T] :=
      (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _).symm
    apply pair.add_left_cancel
    rw [e,eq]
    change (T+u)%T = (2*T+u)%T
    rw [Nat.add_mod_left,Nat.mul_comm 2,Nat.mul_add_mod]
  exact congrArg (A.H (y%T)) m.symm

private theorem envelope (ok : Bounds A r t) (hx : 0 < x) (hy : 0 < y)
    (hs : x+y ≤ side A r t) :
    A.G x y 1 ≤ (A.U-t)*A.L ∧ A.G x y A.U = 0 ∧
    (∀ i j, 0 < i → i ≤ j → j ≤ A.U → A.G x y j ≤ A.G x y i) := by
  obtain ⟨bound,last,mono⟩ := ok ⟨x,by omega⟩ ⟨y,by omega⟩ hx hy hs
  refine ⟨bound,last,?_⟩
  intro i j hi le h
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (mono ⟨j,by omega⟩ (by dsimp;omega)).trans (ih (by omega))

theorem ceiling_spec (pair : x*w+y*u ≤ 2*r*u*w) (hx : 0 < x) (hw : 0 < w) :
    y < 2*r*w ∧ 0 < ceiling r x y w ∧ ceiling r x y w ≤ u := by
  have pos := Nat.mul_pos hx hw
  rw [Nat.mul_right_comm (2*r)] at pair
  have hy : y < 2*r*w := by
    by_contra! neg
    have := Nat.mul_le_mul_right u neg
    omega
  have h : 0 < 2*r*w-y := by omega
  refine ⟨hy,?_,?_⟩
  · apply (Nat.div_pos (by omega : 2*r*w-y ≤ x*w+(2*r*w-y)-1) h)
  · unfold ceiling
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul h).2
    rw [Nat.succ_mul u,Nat.mul_comm u,Nat.sub_mul]
    omega

theorem step (hr : 2 ≤ r) (ht : 0 < t) (ok : Valid A r t)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (hw : 0 < w)
    (eq : x+y+z=degree r t+w) (pair : x*w+y*u ≤ 2*r*u*w) :
    pot A r t x y u + A.K*t ≤ pot A r t y z w + A.K*w := by
  obtain ⟨_,_,cap,torus,bounds,edges⟩ := ok
  have hT : 0 < period r t := by unfold period;positivity
  by_cases big : A.U ≤ w
  · have B : bonus A r t x y u ≤ (A.U-t)*A.L := by
      unfold bonus
      split
      next h =>
        obtain ⟨b,_,m⟩ := envelope bounds hx hy h
        exact (m 1 (min u A.U) (by decide) (by omega) (by omega)).trans b
      · omega
    obtain ⟨b,rot,add⟩ := turn (x:=x) (y:=y) (z:=z) (u:=w-t) torus hT
      (by have := short (t:=t) hr;omega)
    have e := price torus hT y b (w-t)
    rw [add,← rot,Nat.mul_sub A.K,Nat.mul_sub A.L] at e
    have a := Nat.mul_le_mul_left A.K (show t ≤ w by omega)
    have l : (A.U-t)*A.L ≤ A.L*w-A.L*t := by
      rw [← Nat.mul_sub,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right big t)
    unfold pot
    omega
  · have h : x+y < side A r t := by unfold side;omega
    have h' : y+z < side A r t := by unfold side;omega
    obtain ⟨lt,pos,le⟩ := ceiling_spec pair hx hw
    have g := edges ⟨x,by omega⟩ ⟨y,by omega⟩ hx hy h ⟨w,by omega⟩ hw (by dsimp;omega) lt
    dsimp only at g
    rw [show degree r t+w-(x+y)=z by omega] at g
    have m := (envelope bounds hx hy h.le).2.2 (min (ceiling r x y w) A.U) (min u A.U)
      (by omega) (by omega) (by omega)
    unfold pot bonus
    rw [ite_eq_left h.le,ite_eq_left h'.le,min_eq_left (show w ≤ A.U by omega)]
    omega

theorem graph (hr : 2 ≤ r) (ht : 0 < t) (ok : Valid A r t) :
    Claim r (t*(3*r-1)) := by
  by_contra neg
  obtain ⟨n,_,a,b,bad,_⟩ := (width_iff hr ht rfl).mp neg
  let u := excess (t*(3*r-1)) n a
  let P := fun i => (pot A r t (a i) (a (i+1)) (u i) : ℤ)
  have per : Function.Periodic P n := by
    intro i
    unfold P u
    rw [show i+n+1=i+1+n by omega,b.pa i,b.pa (i+1),b.pu i]
  apply not_lt_of_ge _ ((Phase.deficit hr rfl b).mp bad)
  apply Hex.sum_caps (K:=A.K) (by exact_mod_cast ok.1) P per b.pu
  intro i
  unfold P
  exact_mod_cast step hr ht ok (b.live i) (b.live (i+1)) (b.live (i+2))
    (b.full i) (b.full (i+1)) (b.eq i) (b.pair i)

end E612.Odd.Catalog
