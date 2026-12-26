import Odd.SlabPayment

/-! The transfer and cyclic sum of StripLocal and StripCycle with
the new endpoint payment, retaining exactly the original cuts. -/
namespace E612.Odd.Cross.Strip.Tooth
open Scalar Finset
set_option maxHeartbeats 3200000
variable {r d x y z p q w L R : ℕ}

structure Valid (r d : ℕ) (F : ℕ → ℕ → ℚ) : Prop where
  rank : 400 ≤ r
  deg : d=9*(3*r-1)
  size : ∀ x L, |F x L| ≤ credit22 r d x L
  move : ∀ {L x y z R p q w}, Run r d L x y z R p q w →
    F R z - F x L ≤ 2*((r:ℚ)+1)*cost r 9 p q w

variable {F : ℕ → ℕ → ℚ} (v : Valid r d F)
include v

theorem Valid.off (stop : ¬ lit r d L x) : F x L = 0 := by
  have b : reach r d x L ≤ 0 := not_lt.mp (fun j => stop (flip.mp (active j)))
  have l := v.size x L
  unfold credit22 at l
  have cap : min (14*(r:ℚ)-25-x-L)
      (min (((d:ℚ)-2*x-L-26)/2) (((d:ℚ)-x-2*L-26)/2)) ≤ 0 := by
    unfold reach at b
    simp only [min_le_iff] at b ⊢
    rcases b with b|b|b
    · exact .inl (by linarith)
    · exact .inr (.inl (by linarith))
    exact .inr (.inr (by linarith))
  rw [max_eq_left cap,mul_zero] at l
  simpa using l

theorem transfer (live : 0 < L ∧ 0 < x ∧ 0 < z ∧ 0 < R) (h : Window r d L x y z R p q w) :
    F R z - F x L ≤ income r d L x y z R p q w := by
  have h₁ := h.left
  have h₂ := h.eq
  have h₃ := h.right
  have a := halves (r:=r) h.prev h₁
  have b := halves (r:=r) h.mid h₂
  have c := halves (r:=r) h.last h₃
  have hr := le_trans (by decide : 193 ≤ 400) v.rank
  have hd := v.deg
  unfold income share
  by_cases l : lit r d L x
  · by_cases s : lit r d z R
    · have eq : (x:ℚ)+y+z+9 = (3:ℚ)*r*9+q := by
        exact_mod_cast (show x+y+z+9 = 3*r*9+q by
          rw [hd,Nat.mul_sub,Nat.mul_one,show 9*(3*r)=3*r*9 by ring] at h₂
          have := Nat.mul_le_mul_left 9 (show 1 ≤ 3*r by omega)
          rw [show 9*(3*r)=3*r*9 by ring] at this
          omega)
      have join : full r x p + full r y q + full r z w = 2*((r:ℚ)+1)*cost r 9 p q w := by
        unfold full cost
        linear_combination -2*((r:ℚ)+1)*eq
      have m := v.move ⟨h,l,s,live⟩
      simp only [ite_eq_left l,ite_eq_left s,bond]
      linarith only [m,join,a,b,c]
    have e : End r d R z y x L w q p :=
      ⟨⟨h.last,h.mid,h.prev,by omega,by omega,by omega,by
        rw [add_comm,mul_right_comm (2*r)]; exact h.two,by
        rw [add_comm,mul_right_comm (2*r)]; exact h.one⟩,hr,hd,flip.mp l,fun b => s (flip.mp b)⟩
    have price := (abs_le.mp (v.size x L)).1
    rw [credit22_flip] at price
    rw [v.off s]
    have pay := e.funded v.rank
    unfold boundary bond at pay
    simp only [ite_eq_left l,ite_eq_right s,bond]
    linarith only [pay,price,a]
  rw [v.off l]
  by_cases s : lit r d z R
  · have e : End r d L x y z R p q w := ⟨h,hr,hd,s,l⟩
    have price := (abs_le.mp (v.size R z)).2
    have pay := e.funded v.rank
    unfold boundary bond at pay
    simp only [ite_eq_right l,ite_eq_left s,bond]
    linarith only [pay,price,c]
  rw [v.off s]
  simp [s,l]

omit v
variable {n : ℕ} {a u : ℕ → ℕ} (h : Word (2*r) d n a u)
include h
theorem cycle (v : Valid r d F) : 0 ≤ ∑ i ∈ range n, charge r d a u i := by
  let V := fun i => F (a (i+1)) (a i)
  have pv : Function.Periodic V n := by
    intro i;unfold V;rw [show i+n+1=i+1+n by omega,h.pa _,h.pa _]
  have ps : Function.Periodic (start r d a u) n := by
    intro i;simp only [start,mark,lit,show i+n+1=i+1+n by omega,h.pa _,h.pu _]
  have pe : Function.Periodic (edge r d a u) n := by
    intro i;unfold edge;rw [show i+n+1=i+1+n by omega,h.pa _,h.pa _,h.pu _,h.pu _]
  have pl : Function.Periodic (mark r d a) n := by
    intro i;unfold mark;rw [show i+n+1=i+1+n by omega,h.pa _,h.pa _]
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
  have upper := sum_le_sum (s:=range n) (fun i _ => once h (le_trans (by decide : 193 ≤ 400) v.rank) v.deg i)
  rw [sum_sub_distrib,shift _ pv,sub_self,sum_add_distrib,sum_add_distrib,sum_add_distrib] at lower
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,shift _ ps,shift _ pn,shift _ pf,shift _ pe] at upper
  simpa only [edge_eq] using lower.trans upper

omit h in
theorem claim (v : Valid r d F) : Claim r d := by
  have hr : 2 ≤ r := by have := v.rank;omega
  have ht : 0 < (9:ℕ) := by decide
  by_contra no
  obtain ⟨n,_,a,w,bad,_⟩ := (width_iff hr ht v.deg).mp no
  have step := cycle w v
  rw [w.account hr v.deg] at step
  have hn : (∑ i ∈ range n, (a i:ℚ)) < r*9*(n:ℚ) := by unfold failed at bad;exact_mod_cast bad
  have pos : (2:ℚ) ≤ r := by exact_mod_cast hr
  exact step.not_gt (mul_neg_of_pos_of_neg
    (by have : (0:ℚ) < 3*r-1 := by linarith
        positivity) (sub_neg.mpr hn))
end E612.Odd.Cross.Strip.Tooth
