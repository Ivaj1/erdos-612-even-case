import Odd.AtlasProof
import Odd.AtlasChain
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 4800000
variable {s : Params} {p q w i j k : ℕ} {a b c : Point} {y : V}

theorem nsub (a b : ℕ) : ((a-b:ℕ):ℚ)=max ((a:ℚ)-b) 0 := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

theorem max0 (a b : ℚ) : max (max a 0) (max b 0)=max 0 (max a b) := by
  exact le_antisymm (by simp [max_le_iff]) (by simp [max_le_iff])

theorem e1 (p q w : ℕ) : (err1 p q w:ℚ) = max 0
    (max ((p:ℚ)*(2*q-3*p)) (2*(p:ℚ)*q-3*(q:ℚ)^2+3*w*((q:ℚ)-p))) := by
  unfold err1;rw [Nat.cast_max,nsub,nsub,max0];push_cast;congr 2 <;> ring

theorem e3 (p q w : ℕ) : (err3 p q w:ℚ) = max 0
    (max (3*((q:ℚ)-(p+w))*((p:ℚ)-q)-((p:ℚ)+w)*q)
      (3*((q:ℚ)-(p+w))*((w:ℚ)-q)-((p:ℚ)+w)*q)) := by
  unfold err3;dsimp only;rw [Nat.cast_max,nsub,nsub,max0];push_cast;congr 2 <;> ring

def G (s : Params) (x z : ℚ) (p q w : ℕ) :=
  (H s:ℚ)*(p*(x+z+2*q-3*s.t)-q*x)+err1 p q w
def J (s : Params) (x z : ℚ) (p q w : ℕ) :=
  (H s:ℚ)*(((p:ℚ)+w)*(x+z+2*q-3*s.t)-q*(x+z))+err3 p q w
def Dv (s : Params) (p q w i j k : ℕ) (y : V) :=
  i*G s y.x y.z p q w + j*G s y.z y.x w q p + k*J s y.x y.z p q w

theorem dual_neg (h : dualAt s p q w i j k a = true) :
    Dv s p q w i j k (node a) < 0 := by
  simp only [dualAt,decide_eq_true_eq] at h
  have u := (Nat.cast_lt (α:=ℚ)).mpr h
  push_cast at u
  have e : (0:ℚ)<unit := by unfold unit;norm_num
  apply neg_of_mul_neg_left _ e.le
  simp only [Dv,G,J,node]
  field_simp
  linarith only [u]

theorem bary_dv {f : T} (r : f.Bary y) :
    Dv s p q w i j k y = f.α y*Dv s p q w i j k f.a +
      f.β y*Dv s p q w i j k f.b + f.γ y*Dv s p q w i j k f.c := by
  let X := (H s:ℚ)*(i*((p:ℚ)-q)+j*w+k*((p:ℚ)+w-q))
  let Z := (H s:ℚ)*(i*(p:ℚ)+j*((w:ℚ)-q)+k*((p:ℚ)+w-q))
  have aff (a : V) : Dv s p q w i j k a = X*a.x+Z*a.z+Dv s p q w i j k (loc 0 0) := by
    simp only [Dv,G,J,X,Z,loc];ring
  rw [aff y,aff f.a,aff f.b,aff f.c]
  linear_combination -X*r.X - Z*r.Z - Dv s p q w i j k (loc 0 0)*r.sum

def minQ (s : Params) : ℕ := if s.t=6 then 5 else 6

structure Pass (s : Params) (y : V) (p q w : ℕ) : Prop where
  prev : 1≤p
  mid : minQ s≤q
  last : 1≤w
  ne : p+w=q → 3*s.t<2*q
  one : 0 ≤ G s y.x y.z p q w
  two : 0 ≤ G s y.z y.x w q p
  joint : 0 ≤ J s y.x y.z p q w

theorem feasible (m : Pass s y p q w) (r : T.Bary ⟨node a,node b,node c⟩ y) :
    Feasible s a b c p q w := by
  refine ⟨m.ne,?_⟩
  intro i j k x z t
  have h : 0 ≤ Dv s p q w i j k y := add_nonneg
    (add_nonneg (mul_nonneg (by positivity) m.one) (mul_nonneg (by positivity) m.two))
    (mul_nonneg (by positivity) m.joint)
  rw [bary_dv r] at h
  have x' := dual_neg x
  have z' := dual_neg z
  have t' := dual_neg t
  have a1 := mul_nonpos_of_nonneg_of_nonpos r.a x'.le
  have b1 := mul_nonpos_of_nonneg_of_nonpos r.b z'.le
  have c1 := mul_nonpos_of_nonneg_of_nonpos r.c t'.le
  have ha := (mul_eq_zero.mp (show _ * Dv s p q w i j k (node a)=0 from
    le_antisymm a1 (by linarith only [b1,c1,h]))).resolve_right x'.ne
  have hb := (mul_eq_zero.mp (show _ * Dv s p q w i j k (node b)=0 from
    le_antisymm b1 (by linarith only [a1,c1,h]))).resolve_right z'.ne
  have hc := (mul_eq_zero.mp (show _ * Dv s p q w i j k (node c)=0 from
    le_antisymm c1 (by linarith only [a1,b1,h]))).resolve_right t'.ne
  linarith only [r.sum,ha,hb,hc]
end E612.Odd.Cross.Strip.Mesh
