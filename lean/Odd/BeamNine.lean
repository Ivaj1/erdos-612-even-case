import Odd.BeamMove

/-! A surface can pay on the whole half-line of ranks. The two
normalized height losses are tested at its left endpoint only. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam
set_option maxHeartbeats 2400000
variable {s : Spec} {fs : List T} {r d : ℕ}

structure Nine (s : Spec) : Prop extends Fit s where
  t : s.cfg.t=9
  rank : 193 ≤ s.cfg.r
  outer : 66/5 ≤ cut s.cfg
  hi : s.U ≤ 14
  loss : 64/3 ≤ (14-s.U)*scale s.cfg.r
  shi : s.W ≤ 27/2
  sloss : 17 ≤ (27/2-s.W)*scale s.cfg.r

theorem improve {a r : ℕ} (h : a≤r) {u v b : ℚ} (top : u≤v)
    (test : b≤(v-u)*scale a) : u*scale r + b ≤ v*scale r := by
  have e : scale a ≤ scale r := by
    unfold scale; linarith only [show (a:ℚ)≤r by exact_mod_cast h]
  linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr top),test]

theorem size9 (k : Nine s) (h : Surface s fs)
    (hr : s.cfg.r ≤ r) (hd : d=9*(3*r-1)) (x L : ℕ) :
    |Cross.price (pot fs) r x L| ≤ reserve r (reach r d x L) := by
  have rn := k.rank.trans hr
  have rr : 193 ≤ (r:ℚ) := by exact_mod_cast rn
  have nz : 0 < scale r := by unfold scale;linarith
  have eq : (d:ℚ)+9=27*r := by exact_mod_cast (show d+9=27*r by omega)
  have jump : 8*scale r*|pot fs (x/scale r) (L/scale r)| ≤ max 0 (reach r d x L-17) := by
    by_cases zero : pot fs (x/scale r) (L/scale r) = 0
    · rw [zero,abs_zero,mul_zero];exact le_max_left _ _
    obtain ⟨a,b,c⟩ := h.budget (by positivity) (by positivity) zero
    simp only [loc] at a b c
    have e := mul_le_mul_of_nonneg_left a nz.le
    have f := mul_le_mul_of_nonneg_left b nz.le
    have g := mul_le_mul_of_nonneg_left c nz.le
    have x₁ : scale r*((x:ℚ)/scale r)=x := by field_simp
    have z₁ : scale r*((L:ℚ)/scale r)=L := by field_simp
    apply le_trans _ (le_max_right _ _)
    rw [le_sub_iff_add_le,reach,le_min_iff,le_min_iff]
    have hi := improve hr k.hi k.loss
    have shi := improve hr k.shi k.sloss
    have u : scale r = (r:ℚ)-1/3 := rfl
    exact ⟨by linarith only [e,x₁,z₁,u,hi],by linarith only [f,x₁,z₁,u,shi,eq],
      by linarith only [g,x₁,z₁,u,shi,eq]⟩
  unfold Cross.price reserve
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((r:ℚ)+1)*(r*scale r))]
  linarith only [mul_le_mul_of_nonneg_left jump (show 0 ≤ ((r:ℚ)+1)*r by positivity)]

theorem result9 (k : Nine s) (h : Surface s fs) (hr : s.cfg.r≤r) (hd : d=9*(3*r-1)) :
    Claim r d := by
  have rn := k.rank.trans hr
  apply Strip.claim (F:=Cross.price (pot fs) r)
  refine ⟨rn,hd,size9 k h hr hd,?_⟩
  intro L x y z R p q w run
  have rr : 193 ≤ (r:ℚ) := by exact_mod_cast rn
  have a : Strip.Path r d L x y z R p q w := ⟨run,rn,hd⟩
  have b : Segment s.cfg r d L x y z R p q w := by
    refine ⟨run.toWindow,le_trans (by decide : 32≤193) k.rank,hr,?_,?_,?_,?_,?_⟩
    · rw [k.t];omega
    · simp [minQ,k.t];exact a.basics.2.2.2.1
    · intro e;rw [k.t];have := a.omit_equal e;omega
    · rw [k.t]
      intro low
      obtain ⟨e,f⟩ := a.inside low
      have g : (x:ℚ)+L ≤ 13*r := by exact_mod_cast e
      have j : (R:ℚ)+z ≤ 13*r := by exact_mod_cast f
      have top : 13*(r:ℚ)<cut s.cfg*scale r := by
        have nz : 0 ≤ scale r := by unfold scale;linarith
        have e := mul_le_mul_of_nonneg_right k.outer nz
        unfold scale at e ⊢;linarith
      exact ⟨g.trans_lt top,j.trans_lt top⟩
    · rw [k.t];intro pos;exact a.cheap (by omega)
  have nz := b.nz
  have step := b.along (h.sheet.walk (by positivity) (by positivity) (by positivity) (by positivity))
  simp only [point,arc,sub_self,sub_zero,zero_mul,zero_add,one_mul,add_zero,k.t] at step
  unfold Cross.price
  linarith only [mul_le_mul_of_nonneg_left step (show 0 ≤ 2*((r:ℚ)+1) by positivity)]

end E612.Odd.Cross.Strip.Mesh.Beam
