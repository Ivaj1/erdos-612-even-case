import Odd.HexClaim

/-! An exact normal form for potentials on the unbounded pair relaxation.
The end points of an edge belong to the same rank. Only the implication
to the graph bound uses the relaxation of the pivot conditions. -/
namespace E612.Odd.Mirror
open Scalar Finset

abbrev Label := ℕ → ℕ → ℕ → ℝ

def live (r d x y u : ℕ) :=
  0 < x ∧ 0 < y ∧ 0 < u ∧ x+y < d+u ∧ x < 2*r*u

def link (r d x y u w : ℕ) :=
  live r d x y u ∧ live r d y x w ∧ x*w+y*u ≤ 2*r*u*w

def transfer (r d t : ℕ) (P : Label) :=
  ∀ x y u w, link r d x y u w → P x y u+t ≤ P y (d+w-x-y) w+w

def joins (r d : ℕ) (B : Label) :=
  ∀ x y u w, link r d x y u w → 0 ≤ B x y u+B y x w

def sites (r d t : ℕ) (B : Label) :=
  ∀ x y u, live r d x y u → B x y u+B x (d+u-x-y) u ≤ (u:ℝ)-t

variable {r d t x y u w : ℕ} {B P : Label}
set_option maxHeartbeats 1800000

theorem live.swap (h : live r d x y u) : live r d x (d+u-x-y) u := by
  unfold live at *
  omega

theorem link.reverse (h : link r d x y u w) : link r d y x w u := by
  refine ⟨h.2.1,h.1,?_⟩
  rw [add_comm,mul_right_comm (2*r)]
  exact h.2.2

theorem live.exists_link (h : live r d x y u) : ∃ w, link r d x y u w := by
  obtain ⟨x0,y0,u0,_,hi⟩ := id h
  let q := y*u+x+y+1
  have e : y*u ≤ q := by unfold q;omega
  have a : x*q+y*u ≤ 2*r*u*q := by
    calc
      _ ≤ x*q+q := by omega
      _ = (x+1)*q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  have b : y*u < 2*r*q*u := by
    rw [mul_right_comm (2*r)]
    have := Nat.mul_pos x0 (show 0 < q by unfold q;omega)
    omega
  refine ⟨q,h,⟨y0,x0,by unfold q;omega,by unfold q;omega,?_⟩,a⟩
  exact Nat.lt_of_mul_lt_mul_right b

/-- No loss in requiring exact site equalities before taking the envelope. -/
noncomputable def split (d t : ℕ) (P : Label) : Label :=
  fun x y u => ((u:ℝ)-t-P x y u+P x (d+u-x-y) u)/2

theorem equality (h : live r d x y u) (t : ℕ) (P : Label) :
    split d t P x y u + split d t P x (d+u-x-y) u = (u:ℝ)-t := by
  unfold split
  rw [show d+u-x-(d+u-x-y)=y by unfold live at h;omega]
  ring

theorem pair_of_transfer (hp : transfer r d t P) : joins r d (split d t P) := by
  intro x y u w h
  have f := hp x y u w h
  have g := hp y x w u h.reverse
  rw [show d+w-x-y=d+w-y-x by omega] at f
  rw [show d+u-y-x=d+u-x-y by omega] at g
  unfold split
  linarith

theorem transfer_of_pair (a : joins r d B) (b : sites r d t B) :
    transfer r d t (fun x y p => - B x y p) := by
  intro x y u w h
  have e := b y x w h.2.1
  rw [show d+w-y-x=d+w-x-y by omega] at e
  linarith only [a x y u w h,e]

theorem live.up (h : live r d x y u) {v : ℕ} (e : u ≤ v) : live r d x y v := by
  have := Nat.mul_le_mul_left (2*r) e
  unfold live at *
  omega

theorem link.up (h : link r d x y u w) {v : ℕ} (e : u ≤ v) : link r d x y v w := by
  refine ⟨h.1.up e,h.2.1,?_⟩
  have n := Nat.mul_le_mul_right (v-u) h.2.1.2.2.2.2.le
  have eq : v = u+(v-u) := by omega
  conv_lhs => rhs;rw [eq]
  conv_rhs => lhs;rhs;rw [eq]
  nlinarith only [n,h.2.2]

noncomputable def tailset (B : Label) (x y u : ℕ) : Set ℝ :=
  {z | ∃ p ≥ u, z=B x y p}

noncomputable def lower (B : Label) : Label := fun x y u => sInf (tailset B x y u)

theorem bounded (a : joins r d B) (h : live r d x y u) : BddBelow (tailset B x y u) := by
  obtain ⟨w,e⟩ := h.exists_link
  refine ⟨-B y x w,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  linarith only [a x y p w (e.up hp)]

theorem tail_ne (B : Label) (x y u : ℕ) : (tailset B x y u).Nonempty :=
  ⟨_,u,le_rfl,rfl⟩

theorem low (a : joins r d B) (h : live r d x y u) : lower B x y u ≤ B x y u :=
  csInf_le (bounded a h) ⟨u,le_rfl,rfl⟩

theorem lower_joins (a : joins r d B) : joins r d (lower B) := by
  intro x y u w h
  apply neg_le_iff_add_nonneg'.mp
  apply le_csInf (tail_ne _ _ _ _)
  rintro _ ⟨p,hp,rfl⟩
  rw [neg_le]
  apply le_csInf (tail_ne _ _ _ _)
  rintro _ ⟨q,hq,rfl⟩
  have z := a _ _ _ _ ((h.up hq).reverse.up hp)
  linarith

def increasing (r d : ℕ) (B : Label) := ∀ x y u v, live r d x y u → u ≤ v → B x y u ≤ B x y v

theorem lower_increasing (a : joins r d B) : increasing r d (lower B) := by
  intro x y u v h le
  apply le_csInf (tail_ne _ _ _ _)
  rintro _ ⟨p,hp,rfl⟩
  exact csInf_le (bounded a h) ⟨p,le.trans hp,rfl⟩

theorem lower_sites (a : joins r d B) (b : sites r d t B) : sites r d t (lower B) :=
  fun _ _ _ h => (add_le_add (low a h) (low a h.swap)).trans (b _ _ _ h)


/-- Smallest predecessor cap, including the positive missing layer. -/
def first (r d x y w : ℕ) :=
  max (x+y+1-d) ((x*w-1)/(2*r*w-y)+1)

theorem threshold (v : live r d y x w) :
    link r d x y u w ↔ first r d x y w ≤ u := by
  have x0 := v.2.1
  have y0 := v.1
  have w0 := v.2.2.1
  have h := v.2.2.2.2
  have xw := Nat.mul_pos x0 w0
  have scale : (x*w-1)/(2*r*w-y)+1 ≤ u ↔ x*w+y*u ≤ 2*r*u*w := by
    rw [← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul (by omega),
      mul_comm u,Nat.sub_mul,mul_right_comm (2*r) w u]
    omega
  unfold first
  rw [max_le_iff,scale]
  constructor
  · intro a
    exact ⟨by have := a.1.2.2.2.1;omega,a.2.2⟩
  rintro ⟨z,e⟩
  have k : 0 < u := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero] at e
    simp at e
    omega
  have p : x*w < 2*r*u*w := lt_of_lt_of_le (lt_add_of_pos_right _ (Nat.mul_pos y0 k)) e
  exact ⟨⟨x0,y0,k,by omega,Nat.lt_of_mul_lt_mul_right p⟩,v,e⟩

def reduced (r d t : ℕ) (B : Label) :=
  increasing r d B ∧ sites r d t B ∧
  ∀ x y w, live r d y x w → 0 ≤ B x y (first r d x y w)+B y x w

theorem reduced.joins (h : reduced r d t B) : joins r d B := by
  intro x y u w a
  have h₀ := a.2.1
  have first_ok := (threshold (u:=first r d x y w) h₀).mpr le_rfl
  exact (h.2.2 x y w h₀).trans (add_le_add_left
    (h.1 _ _ _ _ first_ok.1 ((threshold h₀).mp a)) _)

theorem equivalent :
    (∃ P, transfer r d t P) ↔ ∃ B, reduced r d t B := by
  constructor
  · rintro ⟨P,hp⟩
    have a := pair_of_transfer hp
    have b : sites r d t (split d t P) := fun _ _ _ h => (equality h t P).le
    exact ⟨_,lower_increasing a,lower_sites a b,fun _ _ _ h =>
      lower_joins a _ _ _ _ ((threshold h).mpr le_rfl)⟩
  rintro ⟨B,h⟩
  exact ⟨_,transfer_of_pair h.joins h.2.1⟩

theorem from_word {n : ℕ} {a c : ℕ → ℕ}
    (h : Word (2*r) d n a c) (i : ℕ) :
    link r d (a i) (a (i+1)) (c i) (c (i+1)) := by
  have e := h.pair i
  have f := h.eq i
  have g := h.eq (i+(n-1))
  have hn := h.pos
  rw [show i+(n-1)+1=i+n by omega,show i+(n-1)+2=i+1+n by omega,
    h.pa i,h.pa (i+1),h.pu i] at g
  have z := h.live (i+(n-1))
  have p := h.live (i+2)
  have l := h.live i
  have m := h.live (i+1)
  have b := h.full i
  have q := h.full (i+1)
  have k := Nat.mul_pos l q
  have j := Nat.mul_pos m b
  have s : a i*c (i+1) < 2*r*c i*c (i+1) := by omega
  have t : a (i+1)*c i < 2*r*c (i+1)*c i := by
    rw [mul_right_comm (2*r)]; omega
  exact ⟨⟨l,m,b,by omega,Nat.lt_of_mul_lt_mul_right s⟩,
    ⟨m,l,q,by omega,Nat.lt_of_mul_lt_mul_right t⟩,e⟩

theorem graph (h : reduced r d t B) (hr : 2 ≤ r) (ht : 0 < t) (hd : d=t*(3*r-1)) :
    Claim r d := by
  obtain ⟨P,p⟩ := equivalent.mpr ⟨B,h⟩
  by_contra neg
  obtain ⟨n,_,a,q,bad,_⟩ := (width_iff hr ht hd).mp neg
  let u := excess d n a
  let V (i : ℕ) := P (a i) (a (i+1)) (u i)
  have per : Function.Periodic V n := by
    intro i
    unfold V u
    rw [show i+n+1=i+1+n by omega,q.pa i,q.pa (i+1),q.pu i]
  have step (i : ℕ) : V i+t ≤ V (i+1)+u (i+1) := by
    have e := p _ _ _ _ (from_word q i)
    rw [show d+excess d n a (i+1)-a i-a (i+1)=a (i+2) by have := q.eq i; omega] at e
    exact e
  have s := sum_le_sum (s:=range n) fun i _ => step i
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    Circuit.shift per,← Nat.cast_sum,Circuit.shift q.pu] at s
  have f : t*n ≤ ∑ i ∈ range n, u i := by
    rw [mul_comm]
    exact_mod_cast le_of_add_le_add_left s
  exact (not_lt_of_ge f) ((Phase.deficit hr hd q).mp bad)

end E612.Odd.Mirror
