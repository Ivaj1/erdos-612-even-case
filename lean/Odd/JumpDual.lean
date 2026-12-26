import Odd.PortFrame
import Odd.StripLocal
import Odd.AtlasLocal

/-! A dual certificate for a moving triangular price. Integer weights
need not balance exactly. We pay for the entire residual at each node
using the allowed absolute height. Every window must occur in a
bounded word of period six. The words need not agree with one another. -/
namespace E612.Odd.Jump
open E612.Odd.Cross
set_option maxHeartbeats 3000000

abbrev Term := ℕ × ℤ

def eval (H : ℕ → ℚ) (u : List Term) : ℚ :=
  (u.map (fun v => H v.1 * (v.2:ℚ))).sum

theorem append (H : ℕ → ℚ) (u v : List Term) :
    eval H (u++v) = eval H u + eval H v := by simp [eval]

def times (n : ℤ) (u : List Term) : List Term := u.map fun v => (v.1,v.2*n)

theorem mul (H : ℕ → ℚ) (n : ℤ) (u : List Term) :
    eval H (times n u) = eval H u * n := by
  induction u with
  | nil => simp [eval,times]
  | cons a u ih =>
    change _ + eval H (times n u) = (_ + eval H u) * _
    rw [ih,add_mul]
    simp [mul_assoc]

def other (i : ℕ) (l : List Term) : ℤ :=
  (l.map (fun v => if v.1=i then 0 else 2*|v.2|)).sum

theorem drift {H : ℕ → ℚ} (b : ∀ i, |H i| ≤ 1) (i : ℕ) (l : List Term) :
    H i * ((l.map Prod.snd).sum : ℤ) - (other i l:ℚ) ≤ eval H l := by
  induction l with
  | nil => simp [other,eval]
  | cons v l ih =>
    have localBound : (H i-H v.1) * v.2 ≤ ((if v.1=i then 0 else 2*|v.2| : ℤ):ℚ) := by
      by_cases e : v.1=i
      · simp [e]
      simp only [ite_eq_right e,Int.cast_mul,Int.cast_ofNat,Int.cast_abs]
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (abs_sub _ _).trans (by linarith [b i,b v.1])
    simp only [eval,other,List.map_cons,List.sum_cons,Int.cast_add] at ih ⊢
    linarith only [localBound,ih]

def leaf (i : ℕ) (l : List Term) : ℤ := |(l.map Prod.snd).sum| + other i l
theorem leafBound {H : ℕ → ℚ} (b : ∀ i, |H i| ≤ 1) (i : ℕ) (l : List Term) :
    -(leaf i l:ℚ) ≤ eval H l := by
  have h := abs_le.mp (show |H i * ((l.map Prod.snd).sum : ℤ)| ≤
      |(((l.map Prod.snd).sum : ℤ):ℚ)| by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (b i))
  unfold leaf
  rw [Int.cast_add,Int.cast_abs]
  linarith only [h.1,drift b i l]

def split (j : ℕ) (l : List Term) := l.filter fun v => decide (v.1<j)
def rest (j : ℕ) (l : List Term) := l.filter fun v => !decide (v.1<j)
theorem partition (H : ℕ → ℚ) (j : ℕ) (l : List Term) :
    eval H (split j l) + eval H (rest j l) = eval H l := by
  induction l with
  | nil => simp [split,rest,eval]
  | cons v l ih =>
    by_cases h : v.1<j <;> simp [split,rest,eval,h] at ih ⊢ <;> linarith

/-- Bucket by node. Even a collision at depth zero is safe by the drift term. -/
def loss : ℕ → ℕ → List Term → ℤ
  | 0,i,l => leaf i l
  | n+1,i,l =>
    if l.isEmpty then 0 else
      let j := i+2^n
      loss n i (split j l) + loss n j (rest j l)

theorem lower {H : ℕ → ℚ} (b : ∀ i, |H i| ≤ 1) (n i : ℕ) (l : List Term) :
    -(loss n i l:ℚ) ≤ eval H l := by
  induction n generalizing i l with
  | zero => exact leafBound b _ _
  | succ n ih =>
    rw [loss]
    split
    · next h => simp [List.isEmpty_iff.mp h,eval]
    dsimp only
    rw [Int.cast_add,neg_add,← partition H (i+2^n) l]
    exact add_le_add (ih _ _) (ih _ _)

structure Config where
  t : ℕ
  k : ℕ
  lo : ℕ
  hi : ℕ
  sc : ℕ
  sh : ℕ

structure Step where
  r : ℕ
  x : ℕ
  z : ℕ
  p : ℕ
  q : ℕ
  w : ℕ
  m : ℕ

def Step.d (s : Step) (c : Config) := c.t*(3*s.r-1)
def Step.y (s : Step) (c : Config) := s.d c + s.q - (s.x+s.z)
def Step.L (s : Step) := s.z+s.p-s.q
def Step.R (s : Step) := s.x+s.w-s.q

def Legal (c : Config) (s : Step) : Prop :=
  c.lo≤ s.r ∧ s.r≤c.hi ∧ 0<s.L ∧ 0<s.x ∧ 0<s.y c ∧ 0<s.z ∧ 0<s.R ∧
  0<s.p ∧ 0<s.q ∧ 0<s.w ∧
  s.L+s.x+s.y c=s.d c+s.p ∧ s.x+s.y c+s.z=s.d c+s.q ∧ s.y c+s.z+s.R=s.d c+s.w ∧
  s.x*s.q+s.y c*s.p≤2*s.r*s.p*s.q ∧ s.y c*s.w+s.z*s.q≤2*s.r*s.q*s.w ∧
  (if c.t=8 then 2*(s.L+s.x)<s.d c ∧ 2*(s.z+s.R)<s.d c
   else Strip.lit s.r (s.d c) s.L s.x ∧ Strip.lit s.r (s.d c) s.z s.R)

instance (c : Config) (s : Step) : Decidable (Legal c s) := by unfold Legal; infer_instance

theorem window {c : Config} {s : Step} (h : Legal c s) :
    Window s.r (s.d c) s.L s.x (s.y c) s.z s.R s.p s.q s.w := by
  obtain ⟨_,_,_,_,_,_,_,a,b,e,f,g,i,j,k,_⟩ := h
  exact ⟨a,b,e,f,g,i,j,k⟩

theorem eight {c : Config} {s : Step} (t : c.t=8) (h : Legal c s) :
    Run s.r (s.d c) s.L s.x (s.y c) s.z s.R s.p s.q s.w := by
  have w := window h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e⟩ := h
  rw [ite_eq_left t] at e
  exact ⟨w,e.1,e.2⟩

theorem nine {c : Config} {s : Step} (t : c.t=9) (h : Legal c s) :
    Strip.Run s.r (s.d c) s.L s.x (s.y c) s.z s.R s.p s.q s.w := by
  have w := window h
  obtain ⟨_,_,l,x,_,z,r,_,_,_,_,_,_,_,_,e⟩ := h
  rw [ite_eq_right (show c.t≠8 by omega)] at e
  exact ⟨w,e.1,e.2,l,x,z,r⟩

def side (c : Config) := (if c.t=8 then 12 else 14)*c.k
def scale (c : Config) := 16*c.sc*c.k

/-- Antisymmetric mesh, node height in units of 1/16, with the clipped
corner for nine. The parameter H at each independent node is in [-1,1]. -/
def vertex (c : Config) (a b w : ℕ) : Term :=
  let i := max a b
  let j := min a b
  let u := 2*(side c-(i+j))
  let h := if c.t=8 then u else min u (27*c.k-(2*i+j))
  (i*(side c+1)+j, if a=b then 0 else if b<a then (w*h:ℕ) else -((w*h:ℕ):ℤ))

/-- Evaluate the two triangles of a square with common moving scale
(sc*r-sh)/(sc*k). Coefficients include the denominator scale c. -/
def point (c : Config) (r x z : ℕ) : List Term :=
  let D := c.sc*r-c.sh
  let a := c.sc*c.k*x
  let b := c.sc*c.k*z
  let i := a/D
  let j := b/D
  let u := a%D
  let v := b%D
  if side c ≤ i+j then [] else
  if u+v≤D then
    [vertex c i j (D-u-v),vertex c (i+1) j u,vertex c i (j+1) v]
  else [vertex c i (j+1) (D-u),vertex c (i+1) j (D-v),vertex c (i+1) (j+1) (u+v-D)]

def price (c : Config) (H : ℕ → ℚ) (r x z : ℕ) :=
  eval H (point c r x z) / scale c

def Realizable (c : Config) (s : Step) : Prop :=
  2 ≤ s.r ∧ Port.Frame s.r (s.d c) s.x (s.y c) s.z s.p s.q s.w

instance (c : Config) (s : Step) : Decidable (Realizable c s) := by
  unfold Realizable Port.Frame
  dsimp only
  infer_instance

structure Fits (c : Config) (H : ℕ → ℚ) : Prop where
  pos : 0 < scale c
  size : ∀ i, |H i| ≤ 1
  jump : ∀ s : Step, Legal c s →
    Port.Occurs s.r (s.d c) s.x (s.y c) s.z s.p s.q s.w →
    (s.r:ℚ)*(price c H s.r s.R s.z - price c H s.r s.x s.L) ≤ cost s.r c.t s.p s.q s.w

def terms (c : Config) (s : Step) : List Term :=
  times (s.r*s.m:ℕ) (point c s.r s.R s.z) ++
    times (-((s.r*s.m:ℕ):ℤ)) (point c s.r s.x s.L)

def rhs (c : Config) (s : Step) : ℤ :=
  (s.m:ℤ)*scale c*((s.r:ℤ)*((s.p:ℤ)+s.q+s.w-3*c.t)+c.t-s.q)

theorem single {c : Config} {H : ℕ → ℚ} (h : Fits c H) {s : Step} (l : Legal c s ∧ Realizable c s) :
    eval H (terms c s) ≤ rhs c s := by
  have pos : (0:ℚ)<scale c := by exact_mod_cast h.pos
  have j := h.jump s l.1 (Port.realize l.2.1 l.2.2)
  unfold price cost at j
  rw [← sub_div,← mul_div_assoc,div_le_iff₀ pos] at j
  unfold terms rhs
  rw [append,mul,mul]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right j (Nat.cast_nonneg (α:=ℚ) s.m)]

theorem total {c : Config} {H : ℕ → ℚ} (h : Fits c H) {l : List Step}
    (v : ∀ s ∈ l, Legal c s ∧ Realizable c s) :
    eval H (l.flatMap (terms c)) ≤ ((l.map (rhs c)).sum:ℤ) := by
  induction l with
  | nil => simp [eval]
  | cons s l ih =>
    rw [List.flatMap_cons,append,List.map_cons,List.sum_cons,Int.cast_add]
    exact add_le_add (single h (v s (by simp))) (ih (fun t g => v t (by simp [g])))

def rejects (c : Config) (l : List Step) : Bool :=
  l.all (fun s => decide (Legal c s ∧ Realizable c s)) &&
  decide ((l.map (rhs c)).sum < -loss 12 0 (l.flatMap (terms c)))

theorem impossible {c : Config} (l : List Step) (e : rejects c l = true) :
    ¬ ∃ H, Fits c H := by
  rw [rejects,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at e
  rintro ⟨H,h⟩
  have t := total h (l:=l) (fun s g => of_decide_eq_true (e.1 s g))
  have k := (lower h.size 12 0 _).trans t
  exact e.2.not_ge (by exact_mod_cast k)

end E612.Odd.Jump
