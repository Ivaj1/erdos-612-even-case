import Odd.PrismEdge

/-! The argument of LinkLine with the two-sided tariff. -/
namespace E612.Odd.Prism
open Joint (Sheet)
open Grid Mesh Finset Hex
set_option maxHeartbeats 6200000
set_option maxRecDepth 6000

def fee (ρ : Plan) (w : ℕ) : ℤ := (ticks ρ w:ℤ)*(8544*toll ρ w+585888)

variable {ρ : Plan} {r c e f u w : ℕ} {b : ℤ}

theorem line (T : Sheet ρ.s) (fit : Linked ρ T) (hp : Safe ρ) (hr : ρ.rank ≤ r) (large : 36 ≤ ρ.reach)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (small : w < 36) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w)
    (hb : b ∈ Hex.band ρ.radius) :
    ∑ i ∈ range (size ρ.radius b),
      (raw ρ T r c e f u w b (run ρ.radius b (up ρ w) i) + 8544*ρ.s.credit w) ≤
      Prism.fee ρ w := by
  let n := Hex.size ρ.radius b
  let k := Hex.ticks ρ w
  let d := Hex.up ρ w
  let g := Hex.run ρ.radius b d
  let m := Mesh.unit ρ.params r
  let y := Hex.trans ρ e b
  let x (i : ℕ) := Hex.trans ρ c (-b-g i)
  let z (i : ℕ) := Hex.trans ρ f (g i)-8544*((w:ℤ)-ρ.s.t)
  let A (i : ℕ) := Hex.label T m (x i) y u
  let B (i : ℕ) := Hex.label T m y (z i) w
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
  have localData (i) (hi : i < n) :
      raw ρ T r c e f u w b (g i) = 8544*(A i-B (i+k))-(F (i+k)-F i) ∧
      A i-B i+ρ.s.credit w ≤ ((w:ℤ)-ρ.s.t)*S i ∧
      A i ≤ ρ.s.budget-incoming ρ w ∧ incoming ρ w ≤ B (i+k) ∧
      (w < ρ.s.t → A i-ρ.s.budget+ρ.s.credit w ≤ ((w:ℤ)-ρ.s.t)*S i ∧
        ρ.s.credit w-B (i+k) ≤ ((w:ℤ)-ρ.s.t)*S (i+k)) := by
    have h : g i ∈ Hex.band ρ.radius ∧ -b-g i ∈ Hex.band ρ.radius := run_bounds hb hi
    have loc := point T hp hr hu hw hw' weight eq
      (mem_Icc.mp h.2) (mem_Icc.mp hb) (mem_Icc.mp h.1) (by omega)
    unfold B F S
    rw [zK]
    exact ⟨loc.1,loc.2.2 small⟩
  have span (j) (_hj : j < k) : I (n+j)-I j ≤ 2 := by
    have h : 3*(n:ℤ) < m := by
      have := (size_bounds hb).2
      have q := Hex.wide hp hr
      unfold Plan.radius at this
      unfold n m Plan.radius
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
      8544*(A i-B (n+i)+ρ.s.credit w-toll ρ w) ≤
        min ((k:ℤ)*(F (i+1)-F i+292944*(I (i+1)-I i)))
          ((k:ℤ)*(F (n+i+1)-F (n+i)+292944*(I (n+i+1)-I (n+i)))) := by
    have dif : w ≠ ρ.s.t := by
      intro e
      have zero : k=0 := by unfold k ticks Joint.Spec.distance; rw [e]; simp
      omega
    have mono : 0 ≤ I (n+i)-I i := by
      unfold I orient
      split
      next pos =>
        apply sub_nonneg.mpr
        apply idx_mono hm
        unfold z g run Hex.trans
        rw [ite_eq_left pos,ite_eq_left pos]
        omega
      next neg =>
        apply sub_nonneg.mpr
        apply neg_le_neg
        apply idx_mono hm
        unfold z g run Hex.trans
        rw [ite_eq_right neg,ite_eq_right neg]
        omega
    have h : g i ∈ Hex.band ρ.radius ∧ -b-g i ∈ Hex.band ρ.radius := run_bounds hb (by omega : i < n)
    let j := n+i-k
    have hj : j < n := by unfold j;omega
    have h' : g j ∈ Hex.band ρ.radius ∧ -b-g j ∈ Hex.band ρ.radius := run_bounds hb hj
    have edge := border T fit small dif hp hr hu hw hw' weight eq
      (mem_Icc.mp h.2) (mem_Icc.mp hb) (mem_Icc.mp h.1) (by omega)
      (mem_Icc.mp h'.1) (mem_Icc.mp h'.2)
    have ej : z (n+i) = Hex.trans ρ f (g j) := by
      have := zK j
      rw [show j+k=n+i by unfold j;omega] at this
      exact this
    have pay : A i-B (n+i)+ρ.s.credit w-toll ρ w ≤
        min (((w:ℤ)-ρ.s.t)*S i) (((w:ℤ)-ρ.s.t)*S (n+i)) := by
      unfold B S
      unfold I at mono
      have gap := span i hi
      unfold I at gap
      rw [ej] at mono gap ⊢
      exact edge mono gap
    obtain ⟨a,b'⟩ := le_min_iff.mp pay
    exact le_min (by linarith only [derivative i,a]) (by linarith only [derivative (n+i),b'])
  have pay (i) (hi : i < n) :
      8544*(A i-B i+ρ.s.credit w) ≤
        (k:ℤ)*(F (i+1)-F i + 292944*(I (i+1)-I i)) := by
    linarith only [derivative i,(localData i hi).2.1]
  unfold Prism.fee
  apply le_trans _ (Link.coupled_slide A B F I kn paired span pay)
  apply sum_le_sum
  intro i hi
  change raw ρ T r c e f u w b (g i) + _ ≤ _
  rw [(localData i (mem_range.mp hi)).1]
  linarith

end E612.Odd.Prism
