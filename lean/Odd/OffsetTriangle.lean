import Odd.OffsetAverage

/-! Integrate an arbitrary state table over all offsets using at most
three entries. The breakpoints are those of the two cumulative quotients.
All coordinates, including ties and zero remainders, use integer arithmetic. -/
namespace E612.Odd.Offset
open Finset Scalar
variable {r s t x y z u w : ℕ} {K : ℤ} {P : Labels}

def cut (r s x : ℕ) := r - s*x%r

theorem stair (hr : 0 < r) (s x : ℕ) {i : ℕ} (hi : i < r) :
    width r s x i = s*x/r + if i < cut r s x then 0 else 1 := by
  have h := Nat.mod_lt (s*x) hr
  have e := Nat.mod_add_div (s*x) r
  unfold width cut
  rw [show i+s*x = (i+s*x%r)+r*(s*x/r) by omega,Nat.add_mul_div_left _ _ hr]
  split
  · rw [Nat.div_eq_of_lt (show i+s*x%r < r by omega),zero_add,add_zero]
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega),Nat.add_comm]

theorem cumulative (hr : 0 < r) (s x y i : ℕ) :
    width r s x i + width r s y (push r s x i) = width r s (x+y) i := by
  have e := Nat.mod_add_div (i+s*x) r
  unfold width push
  rw [show i+s*(x+y) = (i+s*x)%r+s*y+r*((i+s*x)/r) by rw [Nat.mul_add];omega,
    Nat.add_mul_div_left _ _ hr,Nat.add_comm]

def three (a b r : ℕ) (V : ℕ → ℕ → ℤ) : ℤ :=
  (min a b:ℕ)*V 0 0 + (b-a:ℕ)*V 1 0 + (a-b:ℕ)*V 0 1 + (r-max a b:ℕ)*V 1 1

private theorem third_sum (r a b : ℕ) (ha : a ≤ b) (hb : b ≤ r) (v m w : ℤ) :
    (∑ i ∈ range r, if i < a then v else if i < b then m else w) =
      a*v+(b-a:ℕ)*m+(r-b:ℕ)*w := by
  let f (i : ℕ) := if i < a then v else if i < b then m else w
  have zero : ∑ i ∈ range a, f i = a*v := by
    rw [sum_congr rfl (g:=fun _ => v) (fun i h => ite_eq_left (mem_range.mp h)),
      sum_const,card_range,nsmul_eq_mul]
  have mid : ∑ i ∈ range (b-a), f (a+i) = (b-a:ℕ)*m := by
    rw [sum_congr rfl (g:=fun _ => m) (fun i h => by
      have := mem_range.mp h
      simp [f,show a+i < b by omega]),sum_const,card_range,nsmul_eq_mul]
  have last : ∑ i ∈ range (r-b), f (b+i) = (r-b:ℕ)*w := by
    rw [sum_congr rfl (g:=fun _ => w) (fun i _ => by
      simp [f,show ¬b+i < a by omega]),sum_const,card_range,nsmul_eq_mul]
  have e := sum_range_add f b (r-b)
  have g := sum_range_add f a (b-a)
  rw [Nat.add_sub_of_le hb,last] at e
  rw [Nat.add_sub_of_le ha,zero,mid] at g
  exact e.trans (by rw [g])

theorem three_sum {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r) (V : ℕ → ℕ → ℤ) :
    (∑ i ∈ range r, V (if i < a then 0 else 1) (if i < b then 0 else 1)) =
      three a b r V := by
  rcases le_total a b with h|h
  · refine Eq.trans ?_ ((third_sum r a b h hb (V 0 0) (V 1 0) (V 1 1)).trans ?_)
    · apply sum_congr rfl
      intro i _
      split_ifs <;> first | rfl | omega
    · simp [three,min_eq_left h,max_eq_right h,Nat.sub_eq_zero_of_le h]
  · refine Eq.trans ?_ ((third_sum r b a h ha (V 0 0) (V 0 1) (V 1 1)).trans ?_)
    · apply sum_congr rfl
      intro i _
      split_ifs <;> first | rfl | omega
    · simp [three,min_eq_right h,max_eq_left h,Nat.sub_eq_zero_of_le h]

def triangle (P : Labels) (r s x y u : ℕ) :=
  three (cut r s x) (cut r s (x+y)) r fun j k =>
    P (s*x/r+j) (s*(x+y)/r+k-(s*x/r+j)) u

theorem triangle_eq (hr : 0 < r) (P : Labels) (s x y u : ℕ) :
    total P r s x y u = triangle P r s x y u := by
  unfold triangle total
  rw [← three_sum (show cut r s x ≤ r from Nat.sub_le _ _) (show cut r s (x+y) ≤ r from Nat.sub_le _ _)]
  apply sum_congr rfl
  intro i hi
  rw [← stair hr s x (mem_range.mp hi),← stair hr s (x+y) (mem_range.mp hi),
    ← cumulative hr,Nat.add_sub_cancel_left]
  rfl

def Reduced (P : Labels) (K : ℤ) (r s t : ℕ) :=
  ∀ x y z u w : ℕ, 0 < x → 0 < y → 0 < z → 0 < u → 0 < w →
    x*w+y*u ≤ 2*r*u*w → x+y+z=t*(3*r-1)+w →
    triangle P r s x y u + (r*K)*t ≤ triangle P r s y z w + (r*K)*w

theorem local_reduced (hr : 0 < r) (h : Local P K r s t) :
    Reduced P K r s t := by
  intro x y z u w hx hy hz hu hw pair eq
  rw [← triangle_eq hr,← triangle_eq hr]
  exact step hr h hx hy hz hu hw pair eq

theorem reduced_graph (hr : 2 ≤ r) (ht : 0 < t) (hk : 0 < K) (h : Reduced P K r s t) :
    Claim r (t*(3*r-1)) := by
  by_contra neg
  obtain ⟨n,_,a,b,bad,_⟩ := (width_iff hr ht rfl).mp neg
  let u := excess (t*(3*r-1)) n a
  let F := fun i => triangle P r s (a i) (a (i+1)) (u i)
  have per : Function.Periodic F n := by
    intro i
    unfold F u
    rw [show i+n+1=i+1+n by omega,b.pa i,b.pa (i+1),b.pu i]
  apply not_lt_of_ge _ ((Phase.deficit hr rfl b).mp bad)
  apply Hex.sum_caps (K:=r*K) (by positivity) F per b.pu
  intro i
  exact h _ _ _ _ _ (b.live i) (b.live (i+1)) (b.live (i+2))
    (b.full i) (b.full (i+1)) (b.pair i) (b.eq i)

end E612.Odd.Offset
