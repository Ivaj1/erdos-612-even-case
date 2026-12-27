import Odd.KeelEnd

/-! Strip transfer using the new boundary estimate on short ranks. -/
namespace E612.Odd.Cross.Strip.Keel
open Scalar Finset
set_option maxHeartbeats 3200000
section
variable {r d x y z p q w L R : ℕ}
def Contact (r x y p q : ℕ) :=
  ∃ m ≤ 2*r, x ≤ m*p ∧ x+y ≤ m*p+(2*r-m)*q

def Meeting (r x y z p q w : ℕ) :=
  Contact r x y p q ∧ Contact r z y w q

structure Valid (r d : ℕ) (F : ℕ → ℕ → ℚ) : Prop where
  rank : 42 ≤ r
  high : r ≤ 80
  deg : d=9*(3*r-1)
  size : ∀ x L, |F x L| ≤ reserve r (reach r d x L)
  move : ∀ {L x y z R p q w}, Run r d L x y z R p q w → Meeting r x y z p q w →
    F R z - F x L ≤ 2*((r:ℚ)+1)*cost r 9 p q w

variable {F : ℕ → ℕ → ℚ} (v : Valid r d F)
include v

theorem Valid.off (stop : ¬ lit r d L x) : F x L = 0 := by
  have b : reach r d x L ≤ 0 := not_lt.mp (fun j => stop (flip.mp (active j)))
  have l := v.size x L
  unfold reserve at l
  rw [max_eq_left (by linarith),mul_zero] at l
  simpa using l

theorem transfer (touch : Meeting r x y z p q w) (live : 0 < L ∧ 0 < x ∧ 0 < z ∧ 0 < R) (h : Window r d L x y z R p q w) :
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
      have m := v.move ⟨h,l,s,live⟩ touch
      simp only [ite_eq_left l,ite_eq_left s,bond]
      linarith only [m,join,a,b,c]
    have e : End r d R z y x L w q p :=
      ⟨⟨h.last,h.mid,h.prev,by omega,by omega,by omega,by
        rw [add_comm,mul_right_comm (2*r)]; exact h.two,by
        rw [add_comm,mul_right_comm (2*r)]; exact h.one⟩,hr,v.high,hd,flip.mp l,fun b => s (flip.mp b)⟩
    have price := (abs_le.mp (v.size x L)).1
    have eq : reach r d x L = reach r d L x := by
      unfold reach
      rw [min_comm (((d:ℚ)-2*x-L)/2)]
      congr 1
      · ring
      congr 1 <;> ring
    rw [eq] at price
    rw [v.off s]
    have pay := e.pay
    unfold boundary bond at pay
    simp only [ite_eq_left l,ite_eq_right s,bond]
    linarith only [pay,price,a]
  rw [v.off l]
  by_cases s : lit r d z R
  · have e : End r d L x y z R p q w := ⟨h,hr,v.high,hd,s,l⟩
    have price := (abs_le.mp (v.size R z)).2
    have pay := e.pay
    unfold boundary bond at pay
    simp only [ite_eq_right l,ite_eq_left s,bond]
    linarith only [pay,price,c]
  rw [v.off s]
  simp [s,l]
end
variable {r d n : ℕ} {a u : ℕ → ℕ} {F : ℕ → ℕ → ℚ}

variable (h : Word (2*r) d n a u)
include h
theorem meet (i : ℕ) :
    Meeting r (a (i+1)) (a (i+2)) (a (i+3)) (u (i+1)) (u (i+2)) (u (i+3)) := by
  obtain ⟨m,hm,x,_,xy,_⟩ := h.rule i
  have hh := h.rule (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at hh
  obtain ⟨n,hn,z,zy,_,_⟩ := hh
  exact ⟨⟨m,hm,x,xy⟩,⟨n,hn,z,zy⟩⟩

theorem once (hr : 42 ≤ r) (hd : d=9*(3*r-1)) (i : ℕ) :
    start r d a u (i+3) + near r d a u (i+2) + far r d a u (i+1) + stop r d a u i ≤
      edge r d a u (i+3) := by
  have pos : ¬mark r d a (i+3) → 0 ≤ edge r d a u (i+3) := by
    intro no
    rw [edge_eq]
    apply h.safe
    unfold mark lit at no
    unfold small
    omega
  have s₁ := spaced h (i+1)
  have s₂ := spaced h (i+2)
  have s₃ := spaced h (i+3)
  have s₄ := spaced h (i+4)
  simp only [Nat.add_assoc,Nat.reduceAdd] at s₁ s₂ s₃ s₄
  simp only [start,near,far,stop,Nat.add_assoc,Nat.reduceAdd,share]
  by_cases e : mark r d a (i+3)
  · have b : ¬mark r d a (i+1) := fun z => (s₁ z).2 e
    have c : ¬mark r d a (i+2) := fun z => (s₂ z).1 e
    simp only [ite_eq_left e,ite_eq_right b,ite_eq_right c,ite_eq_right (s₃ e).1,ite_eq_right (s₃ e).2,
      edge,bond,Nat.add_assoc,Nat.reduceAdd]
    exact le_of_eq (by ring)
  have ge := pos e
  simp only [ite_eq_right e,zero_add,add_zero]
  by_cases b : mark r d a (i+2)
  · have c : ¬mark r d a (i+1) := fun z => (s₁ z).1 b
    simp [b,c,(s₂ b).2]
  by_cases c : mark r d a (i+4)
  · simp [c,b,(s₄ c).1]
  simp only [ite_eq_right b,ite_eq_right c]
  split_ifs <;> linarith only [ge]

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
    transfer v (meet h i) ⟨h.live _,h.live _,h.live _,h.live _⟩ (window h i)
  have lower := sum_le_sum (s:=range n) (fun i _ => step i)
  have upper := sum_le_sum (s:=range n) (fun i _ => once h v.rank v.deg i)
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
end E612.Odd.Cross.Strip.Keel
