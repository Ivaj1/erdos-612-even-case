import Odd.WindowBarrier

/-! The precise test ruled out by the two families of loops. Arbitrary
positive scales are allowed, including scales smaller than the rank. -/
namespace E612.Odd.Window
open Table.Dilate Table.Drift Scalar Finset
variable {k r s t n : ℕ} {a u : ℕ → ℕ} {A B : ℝ}

structure Possible (k r s t n : ℕ) (b w : ℕ → ℕ) : Prop where
  periodic : Function.Periodic b n
  caps : Function.Periodic w n
  full : ∀ i, 0 < w i
  pair : ∀ i, b (i+1)*w (i+1)+b (i+2)*w i < 2*s*w i*w (i+1) + max (w i) (w (i+1))
  test : Confined k r s t b w

def Criterion (k r s t : ℕ) (A B : ℝ) :=
  ∀ n b w, Possible k r s t n b w →
    0 ≤ A * (∑ i ∈ range n, ((w i:ℤ)-t) : ℤ) +
        B * (∑ i ∈ range n, motion t s b i : ℤ)

theorem impossible (hk : 0 < k) (hs : 2 ≤ s) (ht : 5 ≤ t)
    (hr : q k*s*t < r) (h : Criterion k r s t A B) :
    r*A + s*B ≤ 0 := by
  apply barrier hk hs ht hr
  intro n b w p
  exact h n b w ⟨p.periodic,p.caps,p.full,fun i => by have := p.pair i;have := p.full i;omega,p.test⟩

private theorem expand (ha : Function.Periodic a n) (i m : ℕ) :
    prefixMass a (i+m*n) = prefixMass a i + m*prefixMass a n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm (m*n),← Nat.add_assoc,Nat.add_comm i n, Nat.add_assoc]
    unfold prefixMass at *
    rw [sum_range_add]
    simp_rw [Nat.add_comm n,ha _]
    rw [ih, Nat.succ_mul]
    omega

theorem remainder_period (ha : Function.Periodic a n) (r s : ℕ) :
    Function.Periodic (remd r s a) (r*n) := by
  intro i
  unfold remd
  rw [expand ha i r,Nat.mul_add,show s*(r*prefixMass a n)=s*prefixMass a n*r by ring,
    Nat.add_mul_mod_self_right]

theorem proj_period (ha : Function.Periodic a n) (hr : 0 < r) (s : ℕ) :
    Function.Periodic (proj r s a) (r*n) := by
  intro i
  have e := split_mass r s a (i+r*n)
  have h := remainder_period ha r s
  rw [show i+r*n+1=i+1+r*n by omega,h (i+1),h i,show a (i+r*n)=a i from ha.nat_mul r i] at e
  exact Nat.eq_of_mul_eq_mul_left hr (by have := split_mass r s a i;omega)

theorem sum_error (hr : 2 ≤ r) (s : ℕ) (word : Word (2*r) (t*(3*r-1)) n a u) :
    (r:ℤ)*(∑ i ∈ range (r*n), motion t s (proj r s a) i) =
    s*(∑ i ∈ range (r*n), ((u (i+1):ℤ)-t)) := by
  let e := fun i => (remd r s a i:ℤ)
  have he : Function.Periodic e (r*n) := fun i => by unfold e;rw [remainder_period word.pa r s i]
  have three (m : ℕ) :
      ∑ i ∈ range (r*n), e (i+m) = ∑ i ∈ range (r*n), e i := by
    induction m with
    | zero => simp
    | succ m ih =>
      have per : Function.Periodic (fun i => e (i+m)) (r*n) := by
        intro i
        change e (i+r*n+m) = e (i+m)
        rw [show i+r*n+m=i+m+r*n by omega,he]
      simp only [show ∀ i, i+m.succ=i+1+m by intro i;omega]
      exact (Circuit.shift per).trans ih
  apply sub_eq_zero.mp
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  change ∑ i ∈ range (r*n), err t s r a u i = 0
  simp_rw [exact_error hr s word.eq]
  change ∑ i ∈ range (r*n), (e i-e (i+3)) = 0
  rw [sum_sub_distrib,three 3,sub_self]

theorem graph (hr : 2 ≤ r) (ht : 0 < t)
    (ok : Criterion k r s t A B) (pos : 0 < r*A + s*B) :
    Claim r (t*(3*r-1)) := by
  by_contra ne
  obtain ⟨n,_,a,h,bad,_⟩ := (width_iff hr ht rfl).mp ne
  let u := excess (t*(3*r-1)) n a
  have test : Possible k r s t (r*n) (proj r s a) (fun i => u (i+1)) := by
    refine ⟨proj_period h.pa (by omega) s,?_,fun i => h.full _,?_,genuine hr _ _ h.eq⟩
    · intro i
      change u (i+r*n+1)=u (i+1)
      rw [show i+r*n+1=i+1+r*n by omega]
      exact h.pu.nat_mul r _
    · intro i
      exact project_pair (by omega) s (h.full _) (h.full _) (h.pair (i+1))
  have pay := ok _ _ _ test
  have total := sum_error hr s h
  set D := ∑ i ∈ range (r*n), ((u (i+1):ℤ)-t)
  set M := ∑ i ∈ range (r*n), motion t s (proj r s a) i
  change 0 ≤ A*(D:ℝ)+B*(M:ℝ) at pay
  change (r:ℤ)*M=s*D at total
  have total' : (r:ℝ)*M=s*D := by exact_mod_cast total
  have neg : D < 0 := by
    have q := (Phase.deficit hr rfl h).mp bad
    have sum : ∑ i ∈ range (r*n), u (i+1) = r*∑ i ∈ range n, u i := by
      rw [Circuit.shift (show Function.Periodic u (r*n) from h.pu.nat_mul r)]
      simpa [prefixMass] using expand (show Function.Periodic u n from h.pu) 0 r
    unfold D
    rw [sum_sub_distrib,← Nat.cast_sum,sum_const,card_range,nsmul_eq_mul,sum]
    rw [sub_neg,← Int.natCast_mul,Int.ofNat_lt]
    have sub := Nat.mul_lt_mul_of_pos_left q (by omega : 0 < r)
    change r*(∑ i ∈ range n, u i) < r*(t*n) at sub
    rwa [show r*n*t = r*(t*n) by ring]
  have contra := mul_neg_of_pos_of_neg pos (show (D:ℝ)<0 by exact_mod_cast neg)
  linarith only [contra,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) pay,congrArg (B*·) total']

end E612.Odd.Window
