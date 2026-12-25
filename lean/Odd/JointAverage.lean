import Odd.JointStep

/-! Translation by three balanced permutations of a consecutive interval.
The common coordinate of a layer step is fixed and the two changing
coordinates each cross at most the distance in grid lines, in aggregate. -/
namespace E612.Odd.Joint
open Grid Mesh Finset
open Mesh.Still (mark)
variable {ρ : Spec} {r c e f u w : ℕ}
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def block (T : Sheet ρ) (r c e u : ℕ) (a b : ℕ → ℤ) :=
  ∑ i ∈ range ρ.count, shifted T r c e u (a i) (b i)

def total (T : Sheet ρ) (r c e u : ℕ) :=
  block T r c e u (first ρ) (second ρ) + block T r c e u (second ρ) (last ρ) +
  block T r c e u (last ρ) (first ρ)

def factor (ρ : Spec) : ℤ := 8544*((ρ.count:ℤ)*65536+(ρ.bias:ℤ))

theorem reserve_sum (hp : Safe ρ) (hr : ρ.rank ≤ r) {a b g : ℕ → ℤ}
    (ha : Fits ρ a) (hg : Fits ρ g) (abc : ∀ i, a i+b i+g i = 0) (w e f : ℕ) :
    0 ≤ (ρ.bias:ℤ)*((w:ℤ)-ρ.t) + ∑ i ∈ range ρ.count,
      reserve ρ w (Mesh.unit ρ.params r) (trans ρ e (b i))
        (trans ρ f (g i) - 8544*(w-(ρ.t:ℤ))) (trans ρ f (g i)) := by
  by_cases hw : w < 36
  case neg =>
    have ht := hp.2.1.2.1
    have hn : 0 ≤ (w:ℤ)-ρ.t := by omega
    simp only [reserve,ite_eq_right hw,sum_const_zero,add_zero]
    positivity
  let v := 8544*(w-(ρ.t:ℤ))
  let m := Mesh.unit ρ.params r
  let x := 8544*(f:ℤ)+2848*ρ.offset-v
  let y := 8544*(e:ℤ)+2848*ρ.offset+x
  let A := fun i : ℕ => mark m (x+8544*g i) (x+8544*g i+v)
  let B := fun i : ℕ => mark m (y+8544*(-a i)) (y+8544*(-a i)+v)
  let I := range ρ.count
  have ht := hp.2.1.2.1
  have hv : max 0 v-min 0 v = 8544*(ρ.distance w:ℤ) := by
    unfold Spec.distance v
    omega
  have span : 8544*(2*(ρ.reach:ℤ)+ρ.distance w) < m := by
    have he := Joint.wide hp hr
    unfold Spec.distance m
    omega
  have ea : ∑ i ∈ I, A i ≤ (ρ.distance w:ℤ) :=
    many_marks x _ (unit_pos hp.1 hr) span hv hg
  have eb : ∑ i ∈ I, B i ≤ (ρ.distance w:ℤ) :=
    many_marks y _ (unit_pos hp.1 hr) span hv ha.neg
  have eq : ∀ i : ℕ,
      reserve ρ w m (trans ρ e (b i)) (trans ρ f (g i)-v) (trans ρ f (g i)) =
      (ρ.credit w:ℤ)-((ρ.shock w:ℤ)+ρ.credit w)*(A i+B i) := by
    intro i
    unfold reserve
    rw [ite_eq_left hw]
    have hi := abc i
    have one : trans ρ f (g i) - v = x + 8544*g i := by unfold trans x; ring
    have two : trans ρ e (b i) + (trans ρ f (g i)-v) = y + 8544*(-a i) := by
      unfold trans y x
      linarith only [hi]
    have three : trans ρ f (g i) = x+8544*g i+v := by linarith only [one]
    have four : trans ρ e (b i) + trans ρ f (g i) = y+8544*(-a i)+v := by linarith only [two]
    unfold A B
    rw [two,four,one,three]
  change 0 ≤ (ρ.bias:ℤ)*((w:ℤ)-ρ.t) + ∑ i ∈ I, reserve ρ w m (trans ρ e (b i)) (trans ρ f (g i)-v) (trans ρ f (g i))
  simp only [eq,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have nn : 0 ≤ (ρ.shock w:ℤ)+ρ.credit w := by omega
  have cmp := mul_le_mul_of_nonneg_left (add_le_add ea eb) nn
  have good := hp.2.2.2.2.2 ⟨w,hw⟩
  dsimp only at good
  rw [show I.card=ρ.count from card_range _]
  linarith only [cmp,good]

theorem block_move (T : Sheet ρ) (hp : Safe ρ) (hr : ρ.rank ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w) (eq : c+e+f = ρ.t*(3*r-1)+w)
    {a b g : ℕ → ℤ} (ha : Fits ρ a) (hb : Fits ρ b) (hg : Fits ρ g)
    (abc : ∀ i, a i+b i+g i = 0) :
    block T r c e u a b + factor ρ*ρ.t ≤ block T r e f w b g + factor ρ*w := by
  have all := sum_le_sum (s:=range ρ.count) (fun i hi =>
    move T hp hr hu hw hw' weight eq (ha.1 i (mem_range.mp hi)) (hb.1 i (mem_range.mp hi))
      (hg.1 i (mem_range.mp hi)) (abc i))
  have pos := mul_nonneg (show (0:ℤ) ≤ 8544 by decide) (reserve_sum hp hr ha hg abc w e f)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at all
  rw [← mul_sum] at all
  unfold block factor
  linarith only [all,pos]

theorem step (T : Sheet ρ) (hp : Safe ρ) (hr : ρ.rank ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w) (eq : c+e+f = ρ.t*(3*r-1)+w) :
    total T r c e u + 3*factor ρ*ρ.t ≤ total T r e f w + 3*factor ρ*w := by
  have x := block_move T hp hr hu hw hw' weight eq (fits_first ρ) (fits_second ρ)
    (fits_last ρ) (fun _ => by unfold last; omega)
  have y := block_move T hp hr hu hw hw' weight eq (fits_second ρ) (fits_last ρ)
    (fits_first ρ) (fun _ => by unfold last; omega)
  have z := block_move T hp hr hu hw hw' weight eq (fits_last ρ) (fits_first ρ)
    (fits_second ρ) (fun _ => by unfold last; omega)
  unfold total
  linarith only [x,y,z]

end E612.Odd.Joint
