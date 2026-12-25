import Odd.Projection

/-! Interpolate two solutions with the same excesses and integral
interpolated pivot counts. No divisibility condition on the widths. -/
namespace E612.Odd.Phase
open Scalar
variable {k l K d e D n v w r t s R : ℕ} {a b u m p q : ℕ → ℕ}

theorem scaled_box {lo hi f : ℕ → ℤ} {D : ℤ} {z : ℤ} (hz : 0 < z)
    (per : Function.Periodic f 3) (sum : f 0+f 1+f 2=z*D)
    (le : ∀ i, z*lo i ≤ f i ∧ f i ≤ z*hi i) : Box lo hi D := by
  constructor
  · intro i j e
    have eq : f i=f j := by rw [← periodic_mod per i,e,periodic_mod per]
    apply le_of_mul_le_mul_left _ hz
    have := le i;have := le j;omega
  intro i j k a b c
  rw [← a,← b,← c,periodic_mod per,periodic_mod per,periodic_mod per] at sum
  have := le i;have := le j;have := le k
  constructor <;> apply le_of_mul_le_mul_left _ hz <;> rw [mul_add,mul_add] <;> omega

structure Mix (v w k l K d e D : ℕ) (m p q : ℕ → ℕ) : Prop where
  pos : 0 < v+w
  size : (v+w)*K = v*k+w*l
  degree : (v+w)*D = v*d+w*e
  count : ∀ i, (v+w)*q i = v*m i+w*p i

namespace Mix
variable (c : Mix v w k l K d e D m p q) (h : Fits k d n a u m) (g : Fits l e n b u p)

include c h g
theorem pivot (i : ℕ) : q i ≤ K := by
  apply Nat.le_of_mul_le_mul_left _ c.pos
  rw [c.count,c.size]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h.2 i).1) (Nat.mul_le_mul_left _ (g.2 i).1)

theorem blend (i x : ℕ) :
    (v+w)*bound K u q i x = v*bound k u m i x+w*bound l u p i x := by
  have e : (v+w)*(K-q i)=v*(k-m i)+w*(l-p i) := by
    zify [c.pivot h g i,(h.2 i).1,(g.2 i).1]
    have a := c.size
    have b := c.count i
    zify at a b
    linarith only [a,b]
  unfold bound
  rw [mul_add,← mul_assoc (v+w),← mul_assoc (v+w),c.count,e]
  ring

theorem compatible : capOK K D u q := by
  intro i
  refine ⟨c.pivot h g i,?_⟩
  apply Nat.le_of_mul_le_mul_left _ c.pos
  rw [c.blend h g,mul_add,c.degree]
  linarith only [Nat.mul_le_mul_left v ((bands h).1 i).2,Nat.mul_le_mul_left w ((bands g).1 i).2]

set_option maxHeartbeats 1400000 in
theorem sides (i : ℕ) :
    (v+w)*low K D u q i ≤ v*a (i+2)+w*b (i+2) ∧
    v*a (i+2)+w*b (i+2) ≤ (v+w)*high u q i := by
  obtain ⟨x,y⟩ := (bands h).2 i
  obtain ⟨x',y'⟩ := (bands g).2 i
  simp only [low,max_le_iff,tsub_le_iff_right] at x x' ⊢
  constructor
  · have dist (s x y : ℕ) : s*max x y = max (s*x) (s*y) := by
      rcases le_total x y with h|h
      · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left _ h)]
      rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left _ h)]
    rw [dist,dist,max_le_iff,max_le_iff,mul_one]
    refine ⟨?_,?_,?_⟩
    · linarith only [Nat.mul_le_mul_left v x.1,Nat.mul_le_mul_left w x'.1]
    · rw [Nat.mul_sub,tsub_le_iff_right,c.blend h g,mul_add,c.degree]
      linarith only [Nat.mul_le_mul_left v x.2.1,Nat.mul_le_mul_left w x'.2.1]
    · rw [Nat.mul_sub,tsub_le_iff_right,c.blend h g,mul_add,c.degree]
      linarith only [Nat.mul_le_mul_left v x.2.2,Nat.mul_le_mul_left w x'.2.2]
  unfold high at y y' ⊢
  rw [← mul_assoc (v+w),c.count]
  linarith only [Nat.mul_le_mul_left v y,Nat.mul_le_mul_left w y']

theorem box : project d K D a u q := by
  let f (i : ℕ) : ℤ := w*((b (i+2):ℤ)-a (i+2))
  have vp : (0:ℤ) < ↑(v+w:ℕ) := by exact_mod_cast c.pos
  refine ⟨c.compatible h g,scaled_box (f:=f) vp ?_ ?_ ?_⟩
  · intro i
    exact congrArg (fun z : ℤ => w*z) (displacement h.1 g.1 (i+2))
  · have ex : a 2+a 3+a 4=d+u 3 := h.1.eq 2
    have ey : b 2+b 3+b 4=e+u 3 := g.1.eq 2
    have s := c.degree
    zify at ex ey s
    unfold f
    norm_num
    linarith only [s,congrArg ((w:ℤ)*·) ex,congrArg ((w:ℤ)*·) ey]
  intro i
  have l := (c.sides h g i).1
  have y := (c.sides h g i).2
  zify at l y
  unfold f;push_cast
  constructor <;> linarith only [l,y]

theorem interpolate (three : 3 ∣ n) (pq : Function.Periodic q n) :
    ∃ x, Fits K D n x u q := (project_iff h.1 three pq).mp (c.box h g)
end Mix

theorem interval (hr : 2 ≤ r) (ht : 0 < t) (hs : 2 ≤ s) (hR : 2 ≤ R)
    (h : Fits (2*r) (t*(3*r-1)) n a u m) (g : Fits (2*s) (t*(3*s-1)) n b u p)
    (three : 3 ∣ n) (bad : failed r t n a) (pos : 0 < v+w)
    (rank : (v+w)*R=v*r+w*s) (count : ∀ i, (v+w)*q i=v*m i+w*p i)
    (per : Function.Periodic q n) :
    ¬Claim R (t*(3*R-1)) := by
  have degree : (v+w)*(t*(3*R-1))=v*(t*(3*r-1))+w*(t*(3*s-1)) := by
    zify [show 1 ≤ 3*R by omega,show 1 ≤ 3*r by omega,show 1 ≤ 3*s by omega]
    zify at rank
    linarith only [congrArg ((t:ℤ)*·) rank]
  have mix : Mix v w (2*r) (2*s) (2*R) (t*(3*r-1)) (t*(3*s-1)) (t*(3*R-1)) m p q :=
    ⟨pos,by linarith only [rank],degree,count⟩
  exact change_rank hr ht rfl hR rfl h.1 bad three per (mix.box h g)

end E612.Odd.Phase
