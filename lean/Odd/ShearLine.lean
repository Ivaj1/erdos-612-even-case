import Odd.ShearEdge

/-! Across one row the integer index drops by at most two.
An integral ceiling at the initial index suffices for both endpoints. -/
namespace E612.Odd.Shear
open Hex
open Joint (Sheet)
open Grid Mesh Finset
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

def edgeBound (ρ : Plan) (w : ℕ) : ℤ :=
  if w < ρ.s.t then (spanCost ρ.s:ℤ)+rate ρ.s+1-incoming ρ w
  else Hex.edgeBound ρ w
def fee (ρ : Plan) (w : ℕ) : ℤ :=
  (ticks ρ w:ℤ)*(8544*(edgeBound ρ w+ρ.s.credit w) -
    ticks ρ w*orient (up ρ w) 100269+585888)

variable {ρ : Plan} {r c e f u w : ℕ} {b : ℤ}

theorem line (T : Sheet ρ.s) (fits : Fitted T) (hp : Safe ρ) (hr : ρ.rank ≤ r) (large : 36 ≤ ρ.reach)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (small : w < 36) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w)
    (hb : b ∈ Hex.band ρ.radius) :
    ∑ i ∈ range (size ρ.radius b),
      (raw ρ T r c e f u w b (run ρ.radius b (up ρ w) i) + 8544*ρ.s.credit w) ≤
      fee ρ w := by
  by_cases low : w < ρ.s.t
  case neg =>
    rw [fee,edgeBound,ite_eq_right low]
    exact Hex.line T hp hr large hu hw small hw' weight eq hb
  let n := size ρ.radius b
  let k := ticks ρ w
  let d := up ρ w
  let g := run ρ.radius b d
  let m := Mesh.unit ρ.params r
  let y := trans ρ e b
  let x (i : ℕ) := trans ρ c (-b-g i)
  let z (i : ℕ) := trans ρ f (g i)-8544*((w:ℤ)-ρ.s.t)
  let A (i : ℕ) := label T m (x i) y u
  let B (i : ℕ) := label T m y (z i) w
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
  have zK (i : ℕ) : z (i+k) = trans ρ f (g i) := by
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
  have localBounds (i) (hi : i < n) :
      2*B i ≤ width ρ w+(ρ.s.budget+ρ.s.credit w:ℤ)+(idx m y (z i)+y/m-2847)*rate ρ.s ∧
      (ρ.s.budget+ρ.s.credit w:ℤ)+2*((ρ.s.t:ℤ)-w)*S (i+k)+
        (idx m y (z (i+k))+y/m-2847)*rate ρ.s ≤ width ρ w+2*B (i+k) := by
    have h : g i ∈ Hex.band ρ.radius ∧ -b-g i ∈ Hex.band ρ.radius := run_bounds hb hi
    have loc := coupons T fits hp hr hw low hw' eq
      (mem_Icc.mp h.2) (mem_Icc.mp hb) (mem_Icc.mp h.1) (by omega)
    unfold B S
    rw [zK]
    exact loc
  have down : d = false := by unfold d up; simp [not_le.mpr low]
  have along (i) (hi : i < n+k) :
      (idx m y (z 0)+y/m-2847)*rate ρ.s - 2*(rate ρ.s:ℤ) ≤
        (idx m y (z i)+y/m-2847)*rate ρ.s ∧
      (idx m y (z i)+y/m-2847)*rate ρ.s ≤ (idx m y (z 0)+y/m-2847)*rate ρ.s := by
    have len := (size_bounds hb).2
    have tmax := hp.2.1.2.1
    have q := Hex.wide hp hr
    have zlen : 3*(i:ℤ) < m := by
      unfold n k ticks Joint.Spec.distance at hi
      unfold Plan.radius at len hi
      unfold m
      omega
    have eqz : z i=z 0-3*i := by
      unfold z g run Hex.trans; rw [down];simp;ring
    have a := idx_near hm y (show z 0 ≤ z i+m by omega)
    have b := idx_mono hm y (show z i ≤ z 0 by omega)
    have lt := Int.natCast_nonneg (rate ρ.s)
    rw [← sub_mul]
    exact ⟨mul_le_mul_of_nonneg_right (by omega) lt,mul_le_mul_of_nonneg_right (by omega) lt⟩
  let H := (width ρ w+((ρ.s.budget:ℤ)+ρ.s.credit w)+(idx m y (z 0)+y/m-2847)*rate ρ.s+1)/2
  let X := H-incoming ρ w
  let Y := H-((spanCost ρ.s:ℤ)+rate ρ.s+1)
  let L := orient d 100269
  have fringePay (i : ℕ) (v : ℤ) (hv : v ≤ 0)
      (ht : w < ρ.s.t → v-33423*((ρ.s.t:ℤ)-w) ≤ ((w:ℤ)-ρ.s.t)*S i) :
      8544*v ≤ min 0 ((k:ℤ)*(F (i+1)-F i+292944*(I (i+1)-I i)-L)) := by
    refine le_min (by omega) ?_
    have comp : orient d 3*S i ≤ F (i+1)-F i + 292944*(I (i+1)-I i) :=
      (tick (ρ:=ρ) T hm y (z i) (z (i+1)) d (step i)).2
    have res := mul_le_mul_of_nonneg_left comp (Int.natCast_nonneg k)
    rw [← mul_assoc,scale] at res
    have sc : (k:ℤ)*L = 8544*((w:ℤ)-ρ.s.t)*33423 := by
      rw [← scale]
      unfold L orient
      split <;> ring
    by_cases lt : w < ρ.s.t
    · linarith only [sc,res,ht lt]
    have low : 33423 ≤ S i := (T.slope _ _).1
    have valid := mul_le_mul_of_nonneg_left low (show 0 ≤ (w:ℤ)-ρ.s.t by omega)
    linarith only [sc,res,valid,hv]
  have left (i) (hi : i < k) :
      8544*(A i-X) ≤ min 0 ((k:ℤ)*(F (i+1)-F i+292944*(I (i+1)-I i)-L)) := by
    have hc : A i-X-33423*((ρ.s.t:ℤ)-w) ≤ ((w:ℤ)-ρ.s.t)*S i := by
      have aux : width ρ w+((ρ.s.budget:ℤ)+ρ.s.credit w)+
          (idx m y (z 0)+y/m-2847)*rate ρ.s ≤ 2*H := by unfold H;omega
      unfold X incoming
      rw [ite_eq_right (not_le.mpr low)]
      linarith only [aux,(localData i (by omega)).2.1,(localBounds i (by omega)).1,
        (along i (by omega)).2]
    have bound := mul_le_mul_of_nonpos_left (show 33423 ≤ S i from (T.slope _ _).1)
      (show (w:ℤ)-ρ.s.t ≤ 0 by omega)
    exact fringePay i _ (by linarith only [hc,bound]) (fun _ => hc)
  have right (i) (hi : i < k) :
      8544*(Y-B (n+i)) ≤ min 0
        ((k:ℤ)*(F (n+i+1)-F (n+i)+292944*(I (n+i+1)-I (n+i))-L)) := by
    have he := (localBounds (n+i-k) (by omega)).2
    rw [Nat.sub_add_cancel (by omega : k ≤ n+i)] at he
    have hc : Y-B (n+i)-33423*((ρ.s.t:ℤ)-w) ≤ ((w:ℤ)-ρ.s.t)*S (n+i) := by
      have aux : 2*H ≤ width ρ w+((ρ.s.budget:ℤ)+ρ.s.credit w)+
          (idx m y (z 0)+y/m-2847)*rate ρ.s+1 := by unfold H;omega
      unfold Y
      unfold width at he aux
      linarith only [aux,he,(along (n+i) (by omega)).1]
    have bound := mul_le_mul_of_nonpos_left (show 33423 ≤ S (n+i) from (T.slope _ _).1)
      (show (w:ℤ)-ρ.s.t ≤ 0 by omega)
    exact fringePay (n+i) _ (by linarith only [hc,bound]) (fun _ => hc)
  have pay (i) (hi : i < n) :
      8544*(A i-B i+ρ.s.credit w) ≤
        (k:ℤ)*(F (i+1)-F i + 292944*(I (i+1)-I i)) := by
    have comp : orient d 3*S i ≤ F (i+1)-F i + 292944*(I (i+1)-I i) :=
      (tick (ρ:=ρ) T hm y (z i) (z (i+1)) d (step i)).2
    have res := mul_le_mul_of_nonneg_left comp (Int.natCast_nonneg k)
    rw [← mul_assoc,scale] at res
    linarith only [res,(localData i hi).2.1]
  have ee : edgeBound ρ w = X-Y := by rw [edgeBound,ite_eq_left low];unfold X Y;ring
  unfold fee
  rw [ee]
  apply le_trans _ (debt_slide A B F I kn left right span pay)
  apply sum_le_sum
  intro i hi
  change raw ρ T r c e f u w b (g i) + _ ≤ _
  rw [(localData i (mem_range.mp hi)).1]
  linarith

end E612.Odd.Shear
