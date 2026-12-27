import Odd.KeelBoxes
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Soundness of the two trees. Internal cuts never discard the bisector.
The quantity under test is the boundary charge times 3528·4096²/r². -/
namespace E612.Odd.Keel.Boxes
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
abbrev C : ℚ := 4096

def target (s : Bool) (b d : ℚ) : ℚ :=
  if s then 602*max (max 0 (b+d-28)) (2*b-28)*C*C else 0

def lower (a b c d i _j k l u v x y : ℚ) : ℚ :=
  1764*(a*u*u+3*c*v*v) - 84*max (l*42) (-2*b*k)*C +
  1764*max 0 (2*x+2*y-27*C)*max 0 (i+k) +
  max (-2*max b d*C*C) (7056*C*C-4*(43*C-42*k)*max 0 (1134*C+d*C-42*(x+y)))

def price (p q u v : ℚ) :=
  lower p p q q u u v v u v (p*(C-u)) (q*(C-v))

structure Point (s : Bool) (p q : ℕ) (u v : ℚ) : Prop where
  pp : 1 ≤ p
  qq : 7 ≤ q
  ph : p ≤ 127
  qh : q ≤ 127
  ul : -C ≤ u
  uh : u ≤ C
  vl : -C ≤ v
  vh : v ≤ C
  sum : 0 ≤ u+v
  active : if s then 28 < max (2*p) (p+q) else 14 < max p q
  ymin : (if s then 1054 else 1040)*C ≤ 80*q*(C-v)
  xmax : 42*(p*(C-u)) ≤ 567*C+q*C
  ymax : 42*(q*(C-v)) ≤ 567*C+p*C
  total : 42*(p*(C-u) + q*(C-v)) ≤ 1134*C+q*C

def Leaf (s : Bool) (a b c d i j k l : ℚ) :=
  let x := a*(C-j)
  let y := c*(C-l)
  j+l<0 ∨ (if s then max (2*b) (b+d) ≤ 28 else max b d ≤ 14) ∨
    80*d*(C-k)<(if s then 1054 else 1040)*C ∨ 42*x>567*C+d*C ∨
    42*y>567*C+b*C ∨ 42*(x+y)>1134*C+d*C ∨
    target s b d ≤ lower a b c d i j k l (max (max i 0) (-j)) (max (max k 0) (-l)) x y

theorem castLeaf {s : Bool} {a b c d : ℕ} {i j k l : ℤ}
    (h : leafTest s a b c d i j k l = true) :
    Leaf s a b c d i j k l := by
  unfold leafTest at h
  dsimp only at h
  have hh := of_decide_eq_true h
  unfold Leaf target lower C
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at hh ⊢ <;> exact_mod_cast hh

theorem sqBound {i j x a b : ℚ} (al : 0≤a) (ab : a≤b) (ix : i≤x) (xj : x≤j) :
    a * max (max i 0) (-j) * max (max i 0) (-j) ≤ b*x*x := by
  have k : max (max i 0) (-j) ≤ |x| :=
    max_le (max_le (ix.trans (le_abs_self x)) (abs_nonneg _))
      ((neg_le_neg xj).trans (neg_le_abs x))
  have o : 0 ≤ max (max i 0) (-j) := le_max_of_le_left (le_max_right _ _)
  have t := mul_le_mul ab (mul_self_le_mul_self o k) (mul_self_nonneg _) (al.trans ab)
  have eq : |x| * |x| = x*x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_mul_neg]
  rw [eq] at t
  simpa only [mul_assoc] using t

variable {s : Bool} {p q a b c d : ℕ} {u v : ℚ} {i j k l : ℤ}
theorem accept (f : Point s p q u v) (h : Leaf s a b c d i j k l)
    (ap : a≤p) (pb : p≤b) (cq : c≤q) (qd : q≤d)
    (iu : i≤u) (uj : u≤j) (kv : k≤v) (vl : v≤l) :
    target s p q ≤ price p q u v := by
  have A : (a:ℚ)≤p := by exact_mod_cast ap
  have B : (p:ℚ)≤b := by exact_mod_cast pb
  have G : (c:ℚ)≤q := by exact_mod_cast cq
  have D : (q:ℚ)≤d := by exact_mod_cast qd
  have H : (0:ℚ) < C := by norm_num [C]
  have x : a*(C-j) ≤ p*(C-u) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left uj C) (by positivity : (0:ℚ)≤a)).trans
      (mul_le_mul_of_nonneg_right A (sub_nonneg.mpr f.uh))
  have y : c*(C-l) ≤ q*(C-v) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left vl C) (by positivity : (0:ℚ)≤c)).trans
      (mul_le_mul_of_nonneg_right G (sub_nonneg.mpr f.vh))
  have z : q*(C-v) ≤ d*(C-k) := mul_le_mul D (sub_le_sub_left kv C)
    (sub_nonneg.mpr f.vh) (by positivity)
  unfold Leaf at h
  dsimp only at h
  rcases h with h|h|h|h|h|h|h
  · linarith only [h,uj,vl,f.sum]
  · have m := f.active
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte,max_le_iff] at m h
    · have t : (14:ℚ)<max (p:ℚ) q := by exact_mod_cast m
      exact (t.not_ge (max_le (B.trans h.1) (D.trans h.2))).elim
    · have t : (28:ℚ)<max (2*(p:ℚ)) (p+q) := by exact_mod_cast m
      exact (t.not_ge (max_le (by linarith [h.1]) (by linarith [h.2]))).elim
  · linarith only [f.ymin,z,h]
  · linarith only [f.xmax,x,h,mul_le_mul_of_nonneg_right D H.le]
  · linarith only [f.ymax,y,h,mul_le_mul_of_nonneg_right B H.le]
  · linarith only [f.total,x,y,h,mul_le_mul_of_nonneg_right D H.le]
  have goal : target s p q ≤ target s b d := by
    unfold target
    split
    · have t := max_le_max (max_le_max (le_refl (0:ℚ))
        (show (p:ℚ)+q-28 ≤ (b:ℚ)+d-28 by linarith)) (show 2*(p:ℚ)-28 ≤ 2*(b:ℚ)-28 by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left t (by decide)) H.le) H.le
    exact le_rfl
  apply le_trans (goal.trans h)
  have t₁ := sqBound (by positivity) A iu uj
  have t₂ := sqBound (by positivity) G kv vl
  have err : max (v*42) (-2*p*v) ≤ max ((l:ℚ)*42) (-2*b*(k:ℚ)) := by
    refine max_le (le_max_of_le_left (by linarith only [vl])) ?_
    by_cases e : 0 ≤ v
    · apply le_max_of_le_left
      linarith only [e,vl,mul_nonneg (by positivity : (0:ℚ)≤p) e]
    apply le_max_of_le_right
    linarith only [mul_le_mul_of_nonpos_right B (le_of_not_ge e),
      mul_le_mul_of_nonneg_left kv (by positivity : (0:ℚ)≤b)]
  have t₃ := mul_le_mul (max_le_max (le_refl (0:ℚ))
     (show 2*(a*(C-(j:ℚ)))+2*(c*(C-l))-27*C ≤ 2*(p*(C-u))+2*(q*(C-v))-27*C by linarith only [x,y]))
     (max_le_max (le_refl (0:ℚ)) (add_le_add iu kv)) (le_max_left _ _) (le_max_left _ _)
  have t₄ := mul_le_mul (show 43*C-42*v ≤ 43*C-42*k by linarith only [kv])
    (max_le_max (le_refl (0:ℚ)) (show 1134*C+q*C-42*(p*(C-u)+q*(C-v)) ≤
      1134*C+d*C-42*(a*(C-(j:ℚ))+c*(C-l)) by
        linarith only [x,y,mul_le_mul_of_nonneg_right D H.le]))
    (le_max_left _ _) (by linarith only [H,f.vh,kv])
  unfold price lower
  apply add_le_add
  · linarith only [t₁,t₂,t₃,mul_le_mul_of_nonneg_right err H.le]
  apply max_le_max
  · linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (max_le_max B D) H.le) H.le]
  linarith only [t₄]

theorem check (f : Point s p q u v) (t : Shape)
    (h : verify s a b c d i j k l t = true)
    (ap : a≤p) (pb : p≤b) (cq : c≤q) (qd : q≤d)
    (iu : i≤u) (uj : u≤j) (kv : k≤v) (vl : v≤l) :
    target s p q ≤ price p q u v := by
  induction t generalizing a b c d i j k l with
  | leaf => exact accept f (castLeaf h) ap pb cq qd iu uj kv vl
  | P m _ _ left right =>
    simp only [verify,Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m p with h'|h'
    · exact right h.2 h' pb cq qd iu uj kv vl
    exact left h.1 ap h' cq qd iu uj kv vl
  | Q m _ _ left right =>
    simp only [verify,Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m q with h'|h'
    · exact right h.2 ap pb h' qd iu uj kv vl
    exact left h.1 ap pb cq h' iu uj kv vl
  | U m _ _ left right =>
    simp only [verify,Bool.and_eq_true] at h
    rcases le_total u (m:ℚ) with e|e
    · exact left h.1 ap pb cq qd iu e kv vl
    exact right h.2 ap pb cq qd e uj kv vl
  | V m _ _ left right =>
    simp only [verify,Bool.and_eq_true] at h
    rcases le_total v (m:ℚ) with e|e
    · exact left h.1 ap pb cq qd iu uj kv e
    exact right h.2 ap pb cq qd iu uj e vl

theorem tested (f : Point s p q u v) : target s p q ≤ price p q u v := by
  have t : Covered s := by cases s; exact covered_false; exact covered_true
  obtain ⟨t,e⟩ := t
  apply check f t e f.pp f.ph f.qq f.qh <;> norm_num [C] at * <;>
    first | exact f.ul | exact f.uh | exact f.vl | exact f.vh

end E612.Odd.Keel.Boxes
