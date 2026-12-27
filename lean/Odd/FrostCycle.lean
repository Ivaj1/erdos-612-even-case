import Odd.AtlasLocal

/-! Short transfer on strictly positive words. Only the live part of
the transition rule needs to hold. The endpoint proof is unchanged. -/
namespace E612.Odd.Cross.Short.Frost
open Scalar Finset
set_option maxHeartbeats 3200000
variable {r d t x y z p q w L R : ℕ}

structure Valid (r t d : ℕ) (F : ℕ → ℕ → ℚ) : Prop where
  rank : 32 ≤ r
  mul : t=6 ∨ t=7 ∨ t=8
  deg : d=t*(3*r-1)
  size : ∀ x L, |F x L| ≤ room r d x L
  move : ∀ {L x y z R p q w}, Run r d L x y z R p q w →
    0 < L ∧ 0 < x ∧ 0 < z ∧ 0 < R →
    F R z - F x L ≤ 2*((r:ℚ)+1)*cost r t p q w

variable {F : ℕ → ℕ → ℚ} (v : Valid r t d F)
include v

theorem Valid.off (stop : d ≤ 2*(L+x)) : F x L = 0 := by
  have b : (d:ℚ) ≤ 2*((L:ℚ)+x) := by exact_mod_cast stop
  have l := v.size x L
  unfold room reserve at l
  rw [max_eq_left (by linarith),mul_zero] at l
  simpa using l

theorem transfer (live : 0 < L ∧ 0 < x ∧ 0 < z ∧ 0 < R) (h : Window r d L x y z R p q w) :
    F R z - F x L ≤ income r d L x y z R p q w := by
  have h₁ := h.left
  have h₂ := h.eq
  have h₃ := h.right
  have a := halves (r:=r) h.prev h₁
  have b := halves (r:=r) h.mid h₂
  have c := halves (r:=r) h.last h₃
  have hr := v.rank
  have hd := v.deg
  unfold income share
  by_cases l : 2*(L+x)<d
  · by_cases s : 2*(z+R)<d
    · have eq : (x:ℚ)+y+z+t = (3:ℚ)*r*t+q := by
        exact_mod_cast (show x+y+z+t = 3*r*t+q by
          rw [hd,Nat.mul_sub,Nat.mul_one,show t*(3*r)=3*r*t by ring] at h₂
          have := Nat.mul_le_mul_left t (show 1 ≤ 3*r by omega)
          rw [show t*(3*r)=3*r*t by ring] at this
          omega)
      have join : full r x p + full r y q + full r z w = 2*((r:ℚ)+1)*cost r t p q w := by
        unfold full cost
        linear_combination -2*((r:ℚ)+1)*eq
      have m := v.move ⟨h,l,s⟩ live
      simp only [ite_eq_left l,ite_eq_left s,bond]
      linarith only [m,join,a,b,c]
    have e : End r t d z y x w q p :=
      ⟨hr,v.mul,hd,h.last,h.mid,h.prev,by omega,by
        rw [add_comm,mul_right_comm (2*r)]; exact h.two,by
        rw [add_comm,mul_right_comm (2*r)]; exact h.one,by omega,by omega⟩
    have eq : room r d x L = reserve r (depth d y p) := by
      have f : (L:ℚ)+x+y=d+p := by exact_mod_cast h₁
      unfold room depth;congr 1;linarith
    have price := (abs_le.mp (v.size x L)).1
    rw [eq] at price
    rw [v.off (L:=z) (x:=R) (by omega)]
    have pay := e.pay
    unfold boundary bond at pay
    simp only [ite_eq_left l,ite_eq_right s,bond]
    linarith only [pay,price,a]
  rw [v.off (not_lt.mp l)]
  by_cases s : 2*(z+R)<d
  · have e : End r t d x y z p q w :=
      ⟨hr,v.mul,hd,h.prev,h.mid,h.last,h₂,h.one,h.two,by omega,by omega⟩
    have eq : room r d R z = reserve r (depth d y w) := by
      have f : (y:ℚ)+z+R=d+w := by exact_mod_cast h₃
      unfold room depth;congr 1;linarith
    have price := (abs_le.mp (v.size R z)).2
    rw [eq] at price
    have pay := e.pay
    unfold boundary bond at pay
    simp only [ite_eq_right l,ite_eq_left s,bond]
    linarith only [pay,price,c]
  rw [v.off (L:=z) (x:=R) (by omega)]
  simp [s,l]
omit v
variable {n : ℕ} {a u : ℕ → ℕ} (h : Word (2*r) d n a u)
include h
theorem cycle (v : Valid r t d F) : 0 ≤ ∑ i ∈ range n, charge r d a u i := by
  let V := fun i => F (a (i+1)) (a i)
  have pv : Function.Periodic V n := by
    intro i;unfold V;rw [show i+n+1=i+1+n by omega,h.pa _,h.pa _]
  have ps : Function.Periodic (start r d a u) n := by
    intro i;simp only [start,small,show i+n+1=i+1+n by omega,h.pa _,h.pu _]
  have pe : Function.Periodic (edge r d a u) n := by
    intro i;unfold edge;rw [show i+n+1=i+1+n by omega,h.pa _,h.pa _,h.pu _,h.pu _]
  have pl : Function.Periodic (small d a) n := by
    intro i;unfold small;rw [show i+n+1=i+1+n by omega,h.pa _,h.pa _]
  have pn : Function.Periodic (near r d a u) n := by
    intro i;unfold near
    simp only [show i+n+3=i+3+n by omega,show i+n+1=i+1+n by omega,pl _,pe _]
  have pf : Function.Periodic (far r d a u) n := by
    intro i;unfold far
    simp only [show i+n+3=i+3+n by omega,show i+n+2=i+2+n by omega,pl _,pe _]
  have step (i : ℕ) : V (i+3)-V i ≤
      start r d a u i + near r d a u i + far r d a u i + stop r d a u i :=
    transfer v ⟨h.live _,h.live _,h.live _,h.live _⟩ (window h i)
  have lower := sum_le_sum (s:=range n) (fun i _ => step i)
  have upper := sum_le_sum (s:=range n) (fun i _ => once h i)
  rw [sum_sub_distrib,shift _ pv,sub_self,sum_add_distrib,sum_add_distrib,sum_add_distrib] at lower
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,shift _ ps,shift _ pn,shift _ pf,shift _ pe] at upper
  simpa only [edge_eq] using lower.trans upper

omit h in
theorem claim (v : Valid r t d F) : Claim r d := by
  have hr : 2 ≤ r := by have := v.rank;omega
  have ht : 0 < t := by have := v.mul;omega
  by_contra no
  obtain ⟨n,_,a,w,bad,_⟩ := (width_iff hr ht v.deg).mp no
  have step := cycle w v
  rw [w.account hr v.deg] at step
  have hn : (∑ i ∈ range n, (a i:ℚ)) < r*t*(n:ℚ) := by unfold failed at bad;exact_mod_cast bad
  have pos : (2:ℚ) ≤ r := by exact_mod_cast hr
  exact step.not_gt (mul_neg_of_pos_of_neg
    (by have : (0:ℚ) < 3*r-1 := by linarith
        positivity) (sub_neg.mpr hn))
end E612.Odd.Cross.Short.Frost
