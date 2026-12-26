import Odd.RimBorder

/-! Reuse the coupled slide, with the exterior reserve set to zero.
Even the two extreme translations are less than one mesh unit apart. -/
namespace E612.Odd.Rim
open Hex (Plan band run size up ticks tick elev tick_scale size_bounds run_bounds orient)
open Vary (Tariff Fund fee)
open Joint (Sheet)
open Grid Mesh Finset
set_option maxHeartbeats 6200000
set_option maxRecDepth 6000

open Reserve (rate Extra)
open Link (coupled_slide)
variable {M : Tariff} {ρ : Plan} {r c e f u w : ℕ} {b : ℤ}

theorem line {p : Pad} {E : Extra} (T : Sheet ρ.s) (fit : Fund ρ M T E)
    (pd : FitsPad ρ M p) (bd : Border T p) (hc : 1 ≤ c) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hp : Safe ρ) (hr : ρ.rank ≤ r) (large : 36 ≤ ρ.reach)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (small : w < 36) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w)
    (hb : b ∈ band ρ.radius) :
    ∑ i ∈ range (size ρ.radius b),
      (raw p ρ T r c e f u w b (run ρ.radius b (up ρ w) i) + 8544*M.credit w) ≤
      fee ρ M w := by
  let n := Hex.size ρ.radius b
  let k := Hex.ticks ρ w
  let d := Hex.up ρ w
  let g := Hex.run ρ.radius b d
  let m := Mesh.unit ρ.params r
  let y := Hex.trans ρ e b
  let x (i : ℕ) := Hex.trans ρ c (-b-g i)
  let z (i : ℕ) := Hex.trans ρ f (g i)-8544*((w:ℤ)-ρ.s.t)
  let A (i : ℕ) := charge p T m (x i) y u
  let B (i : ℕ) := charge p T m y (z i) w
  let F (i : ℕ) := elev T.P m y (z i)
  let I (i : ℕ) := orient d (idx m y (z i))
  let S (i : ℕ) := 65536 + slope T.P (y/m) (idx m y (z i))
  have hm : 0 < m := unit_pos hp.1 hr
  have kn : k ≤ n := by
    have := (size_bounds hb).1
    have ht := hp.2.1.2.1
    unfold n k ticks Joint.Spec.distance
    unfold Plan.radius at *
    omega
  have scale : (k:ℤ)*orient d 3 = 8544*((w:ℤ)-ρ.s.t) := tick_scale ρ w
  have zK (i : ℕ) : z (i+k) = Hex.trans ρ f (g i) := by
    have h : z (i+k) = z i + k*orient d 3 := by
      unfold z g run Hex.trans orient
      split <;> push_cast <;> ring
    rw [h,scale]
    unfold z
    ring
  have step (i : ℕ) : z (i+1) = z i+orient d 3 := by
    unfold z g run Hex.trans orient
    split <;> push_cast <;> ring
  have kn' : k < n := by
    have := (size_bounds hb).1
    have ht := hp.2.1.2.1
    unfold n k ticks Joint.Spec.distance
    unfold Plan.radius at *
    omega
  let D (i : ℕ) := extra E (y/m) (idx m y (z i)) w
  obtain ⟨q,qmem,qmin⟩ := exists_min_image (Ico k n) D ⟨k,mem_Ico.mpr ⟨le_rfl,kn'⟩⟩
  obtain ⟨kq,qn⟩ := mem_Ico.mp qmem
  let Y : ℤ := D q
  have Ypos : 0 ≤ Y := Int.natCast_nonneg _
  let B' (i : ℕ) := if i < k then B i + Y else B i
  have raised (i : ℕ) (hi : k ≤ i) : B' i = B i := ite_eq_right (by omega)
  have monotone : Monotone I := by
    intro l h lh
    unfold I orient
    split
    next pos =>
      apply idx_mono hm
      unfold z g run Hex.trans
      rw [ite_eq_left pos,ite_eq_left pos]
      omega
    next neg =>
      apply neg_le_neg
      apply idx_mono hm
      unfold z g run Hex.trans
      rw [ite_eq_right neg,ite_eq_right neg]
      omega
  have localData (i) (hi : i < n) :
      raw p ρ T r c e f u w b (g i) = 8544*(A i-B (i+k))-(F (i+k)-F i) ∧
      A i-B' i+((M.credit w:ℤ)+Y) ≤ ((w:ℤ)-ρ.s.t)*S i := by
    have h : g i ∈ band ρ.radius ∧ -b-g i ∈ band ρ.radius := run_bounds hb hi
    have loc := point (a:=-b-g i) (b:=b) (g:=g i) (u:=u) pd.1 T hp hr eq (by omega)
    constructor
    · unfold B F
      rw [zK]
      exact loc.1
    have pay : A i-B i+M.credit w+(D i:ℤ) ≤ ((w:ℤ)-ρ.s.t)*S i :=
      (border T fit pd bd hc he hf small hp hr hu hw hw' weight eq
        (mem_Icc.mp h.2) (mem_Icc.mp hb) (mem_Icc.mp h.1) (by omega)
        (mem_Icc.mp h.1) (mem_Icc.mp h.2)).1
    by_cases p : i < k
    · rw [show B' i=B i+Y from ite_eq_left p]
      linarith only [pay,Int.natCast_nonneg (D i)]
    have yq : Y ≤ (D i:ℤ) := Int.ofNat_le.mpr (qmin i (mem_Ico.mpr ⟨by omega,hi⟩))
    rw [raised i (by omega)]
    linarith only [pay,yq]
  have span (j) (_hj : j < k) : I (n+j)-I j ≤ 2 := by
    have h : 3*(n:ℤ) < m := by
      have := (size_bounds hb).2
      have q := wide hp hr
      unfold n m
      omega
    unfold I orient
    split
    next pos =>
      have zz : z (n+j) ≤ z j+m := by
        unfold z g run Hex.trans
        rw [ite_eq_left pos,ite_eq_left pos]
        omega
      have := idx_near hm y zz
      omega
    next neg =>
      have zz : z j ≤ z (n+j)+m := by
        unfold z g run Hex.trans
        rw [ite_eq_right neg,ite_eq_right neg]
        omega
      have := idx_near hm y zz
      omega
  have derivative (i : ℕ) :
      8544*(((w:ℤ)-ρ.s.t)*S i) ≤ (k:ℤ)*(F (i+1)-F i+292944*(I (i+1)-I i)) := by
    have comp : orient d 3*S i ≤ F (i+1)-F i + 292944*(I (i+1)-I i) :=
      (tick (ρ:=ρ) T hm y (z i) (z (i+1)) d (step i)).2
    have res := mul_le_mul_of_nonneg_left comp (Int.natCast_nonneg k)
    rw [← mul_assoc,scale] at res
    linarith only [res]
  have paired (i) (hi : i < k) :
      8544*(A i-B' (n+i)+((M.credit w:ℤ)+Y)-(M.toll w+rate ρ w*Y)) ≤
        min ((k:ℤ)*(F (i+1)-F i+292944*(I (i+1)-I i)))
          ((k:ℤ)*(F (n+i+1)-F (n+i)+292944*(I (n+i+1)-I (n+i)))) := by
    have dif : w ≠ ρ.s.t := by
      intro e
      have zero : k=0 := by unfold k ticks Joint.Spec.distance; rw [e]; simp
      omega
    have near : I i ≤ I q := monotone (by omega)
    have far : I q ≤ I (n+i) := monotone (by omega)
    rw [raised _ (by omega)]
    have h : g i ∈ band ρ.radius ∧ -b-g i ∈ band ρ.radius := run_bounds hb (by omega : i < n)
    let j := n+i-k
    have hj : j < n := by unfold j;omega
    have h' : g j ∈ band ρ.radius ∧ -b-g j ∈ band ρ.radius := run_bounds hb hj
    have edge := border T fit pd bd hc he hf small hp hr hu hw hw' weight eq
      (mem_Icc.mp h.2) (mem_Icc.mp hb) (mem_Icc.mp h.1) (by omega)
      (mem_Icc.mp h'.1) (mem_Icc.mp h'.2)
    have ej : z (n+i) = Hex.trans ρ f (g j) := by
      have := zK j
      rw [show j+k=n+i by unfold j;omega] at this
      exact this
    have pay : A i-B (n+i)+M.credit w+Y-(M.toll w+rate ρ w*Y) ≤
        min (((w:ℤ)-ρ.s.t)*S i) (((w:ℤ)-ρ.s.t)*S (n+i)) := by
      unfold B S
      unfold I at near far
      have gap := span i hi
      unfold I at gap
      rw [ej] at far gap ⊢
      have width : 3*(n:ℤ) < m := by
        have := (size_bounds hb).2
        have hwide := wide hp hr
        unfold n m
        omega
      have sep : z (n+i)-z i < m := by
        unfold z g run Hex.trans
        split_ifs <;> omega
      rw [ej] at sep
      exact edge.2 (idx m y (z q)) dif near far gap sep
    obtain ⟨a,b'⟩ := le_min_iff.mp pay
    exact le_min (by linarith only [derivative i,a]) (by linarith only [derivative (n+i),b'])
  have pay (i) (hi : i < n) :
      8544*(A i-B' i+((M.credit w:ℤ)+Y)) ≤
        (k:ℤ)*(F (i+1)-F i + 292944*(I (i+1)-I i)) := by
    linarith only [derivative i,(localData i hi).2]
  have slide := coupled_slide A B' F I kn paired span pay
  have lift : (∑ i ∈ range n, (raw p ρ T r c e f u w b (g i) + 8544*M.credit w)) +
      (n:ℤ)*(8544*Y) ≤ (k:ℤ)*(8544*(M.toll w+rate ρ w*Y)+585888) := by
    refine le_trans ?_ slide
    rw [← show ∑ _i ∈ range n, 8544*Y = (n:ℤ)*(8544*Y) by rw [sum_const,card_range,nsmul_eq_mul],
      ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [(localData i (mem_range.mp hi)).1, raised (i+k) (by omega)]
    linarith
  have budget : (k:ℤ)*rate ρ w ≤ n := by
    unfold k ticks rate
    norm_cast
    rw [Nat.mul_assoc]
    rw [Nat.mul_comm (ρ.s.distance w)]
    have h := Nat.mul_le_mul_left 2848 (Nat.div_mul_le_self ρ.reach (ρ.s.distance w))
    exact h.trans ((Nat.le_succ _).trans (size_bounds hb).1)
  have e := mul_le_mul_of_nonneg_right budget Ypos
  change _ ≤ (k:ℤ)*(8544*M.toll w+585888)
  linarith only [lift,e]

end E612.Odd.Rim
