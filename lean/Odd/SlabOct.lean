import Odd.SlabOctCycle
import Odd.BeamEight

/-! The shorter reserve also works with a movable normalized cutoff.
The strict four-unit slack at the zero-price boundary pays for the
difference between r and its normalization. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam.Improved
set_option maxHeartbeats 2600000
variable {s : Spec} {fs : List T} {r d : ℕ}

structure Oct (s : Spec) : Prop extends Fit s where
  t : s.cfg.t=8
  rank : 80 ≤ s.cfg.r
  outer : 11 ≤ cut s.cfg
  hi : s.U ≤ 12
  loss : 27/2 ≤ (12-s.U)*scale s.cfg.r

theorem octavo {x y z p q w L R : ℕ} (a : Cross.Run r d L x y z R p q w)
    (k : Oct s) (hr : s.cfg.r ≤ r) (hd : d=8*(3*r-1)) :
    Segment s.cfg r d L x y z R p q w := by
  have rn := k.rank.trans hr
  have rr : 32 ≤ (r:ℚ) := by exact_mod_cast (show 32≤r by omega)
  have h := a.left
  have b := a.eq
  have t := a.right
  have i := a.incoming
  have hp := a.prev
  have hw := a.last
  have yb : y≤2*r*q := Nat.le_of_mul_le_mul_right (by have := a.two;omega) hw
  have hq : 6≤q := by
    by_contra! no
    have := Nat.mul_le_mul_left (2*r) (show q ≤ 5 by omega)
    omega
  have u : (x+z)*q+y*(p+w) ≤ 2*r*q*(p+w) := by
    have v := a.one
    rw [mul_right_comm (2*r)] at v
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
    have := a.two
    omega
  refine ⟨a.toWindow,le_trans (by decide : 32≤80) k.rank,hr,?_,?_,?_,?_,?_⟩
  · rw [k.t];omega
  · simp [minQ,k.t];exact hq
  · intro e;rw [k.t]
    rw [e,← Nat.add_mul] at u
    have ub := Nat.le_of_mul_le_mul_right u a.mid
    by_contra! no
    have high : q≤12 := by omega
    interval_cases q <;> omega
  · rw [k.t];intro low
    have gap := Nat.mul_le_mul_right (24-q-(p+w)) yb
    have u' : (x+z)*q+y*(24-q) ≤ 2*r*q*(24-q) := by
      have e : 24-q=p+w+(24-q-(p+w)) := by omega
      rw [e,Nat.mul_add y,Nat.mul_add (2*r*q)]
      omega
    have both : 13≤q ∧ x+z+4 ≤ 11*r := by
      clear gap u
      have qh : q ≤ 22 := by omega
      interval_cases q <;> norm_num at u' ⊢ <;> omega
    have g : (x:ℚ)+L+4 ≤ 11*r := by exact_mod_cast (show x+L+4 ≤ 11*r by omega)
    have j : (R:ℚ)+z+4 ≤ 11*r := by exact_mod_cast (show R+z+4 ≤ 11*r by omega)
    have e := mul_le_mul_of_nonneg_right k.outer (show 0 ≤ scale r by unfold scale;linarith)
    unfold scale at e ⊢
    constructor <;> linarith
  · rw [k.t];intro high
    have pos : (25:ℚ) ≤ p+q+w := by exact_mod_cast (show 25 ≤ p+q+w by omega)
    have m := mul_le_mul_of_nonneg_right rr (show (0:ℚ) ≤ p+q+w-24 by linarith)
    unfold cost
    push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) p,Nat.cast_nonneg (α:=ℚ) w]

theorem size8 (k : Oct s) (h : Surface s fs)
    (hr : s.cfg.r ≤ r) (hd : d=8*(3*r-1)) (x L : ℕ) :
    |Cross.price (pot fs) r x L| ≤ Short.room22 r d x L := by
  have rn := k.rank.trans hr
  have rr : 32 ≤ (r:ℚ) := by exact_mod_cast (show 32≤r by omega)
  have nz : 0 < scale r := by unfold scale;linarith
  have eq : (d:ℚ)+8=24*r := by exact_mod_cast (show d+8=24*r by omega)
  have jump : 8*scale r*|pot fs (x/scale r) (L/scale r)| ≤ max 0 ((d:ℚ)/2-x-L-27/2) := by
    by_cases zero : pot fs (x/scale r) (L/scale r) = 0
    · rw [zero,abs_zero,mul_zero];exact le_max_left _ _
    have a := (h.budget (by positivity) (by positivity) zero).1
    simp only [loc] at a
    have e := mul_le_mul_of_nonneg_left a nz.le
    have x₁ : scale r*((x:ℚ)/scale r)=x := by field_simp
    have z₁ : scale r*((L:ℚ)/scale r)=L := by field_simp
    apply le_trans _ (le_max_right _ _)
    have hi := improve hr k.hi k.loss
    have u : scale r = (r:ℚ)-1/3 := rfl
    linarith only [e,x₁,z₁,u,hi,eq]
  unfold Cross.price Short.room22 Short.credit
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((r:ℚ)+1)*(r*scale r))]
  linarith only [mul_le_mul_of_nonneg_left jump (show 0 ≤ ((r:ℚ)+1)*r by positivity)]

theorem result8 (k : Oct s) (h : Surface s fs) (hr : s.cfg.r≤r) (hd : d=8*(3*r-1)) :
    Claim r d := by
  apply Short.Improved.claim (t:=8) (F:=Cross.price (pot fs) r)
  refine ⟨k.rank.trans hr,by decide,hd,size8 k h hr hd,?_⟩
  intro L x y z R p q w run
  have b := octavo run k hr hd
  have nz := b.nz
  have step := b.along (h.sheet.walk (by positivity) (by positivity) (by positivity) (by positivity))
  simp only [point,arc,sub_self,sub_zero,zero_mul,zero_add,one_mul,add_zero,k.t] at step
  unfold Cross.price
  linarith only [mul_le_mul_of_nonneg_left step (show 0 ≤ 2*((r:ℚ)+1) by positivity)]

end E612.Odd.Cross.Strip.Mesh.Beam.Improved
