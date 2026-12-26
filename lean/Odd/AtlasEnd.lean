import Odd.CrossCycle
/-! An endpoint estimate for t = 6, 7, 8 and r ≥ 32. The reserve starts
16 units from the edge. The exterior price has either sign. -/
namespace E612.Odd.Cross.Short
set_option maxHeartbeats 3200000
def reserve (r : ℕ) (l : ℚ) := ((r:ℚ)+1)*r/4*max 0 (l-16)
def room (r d x L : ℕ) := reserve r ((d:ℚ)/2-x-L)

structure End (r t d x y z p q w : ℕ) : Prop where
  rank : 32 ≤ r
  mul : t=6 ∨ t=7 ∨ t=8
  deg : d=t*(3*r-1)
  prev : 0 < p
  mid : 0 < q
  last : 0 < w
  eq : x+y+z=d+q
  one : x*q+y*p ≤ 2*r*p*q
  two : y*w+z*q ≤ 2*r*q*w
  wide : d+2*w < 2*y
  stop : 2*y ≤ d+2*p

namespace End
variable {r d t x y z p q w : ℕ} (h : End r t d x y z p q w)
include h
theorem data :
    (32:ℚ) ≤ r ∧ 0 < depth d y w ∧ depth d y w + w ≤ p ∧ (d:ℚ) ≤ 24*r := by
  have a := h.rank
  have b := h.wide
  have c := h.stop
  have f : d ≤ 24*r := by
    have := h.deg;rcases h.mul with e|e|e <;> rw [e] at this <;> omega
  have bb : (d:ℚ)+2*w < 2*y := by exact_mod_cast b
  have cc : 2*(y:ℚ) ≤ d+2*p := by exact_mod_cast c
  unfold depth
  exact ⟨by exact_mod_cast a,by linarith,by linarith,by exact_mod_cast f⟩

theorem bound :
    p*(g r x p)^2/2 + 3*q*(g r y q)^2/2 + 2*depth d y w*g r y q ≤
      boundary r d x y z p q w := by
  have w₁ : (d:ℚ) ≤ 2*((x:ℚ)+y) := by
    have := h.wide;exact_mod_cast (show d≤2*(x+y) by omega)
  have ex := mul_nonneg (sub_nonneg.mpr w₁) (gaps h.prev h.mid h.one)
  have ey := mul_nonneg (sub_nonneg.mpr (show g r y q ≤ (r:ℚ)+1 by
    unfold g; linarith [show (0:ℚ)≤(y:ℚ)/q by positivity]))
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (gaps h.mid h.last h.two))
  have g₂ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (sq_nonneg (g r y q))
  have e := gap_eq r z h.last
  unfold boundary half bond full depth
  unfold half
  linarith only [ex,ey,g₂,congrArg (fun v => g r y q*v) e,e,congrArg (fun v => (r:ℚ)*v) e]

theorem widePay (big : 16 ≤ depth d y w+w) :
    reserve r (depth d y w) ≤ boundary r d x y z p q w := by
  obtain ⟨rr,L,U,D⟩ := h.data
  have s : (x:ℚ)+y+z=d+q := by exact_mod_cast h.eq
  have A := gap_eq r x h.prev
  have B := gap_eq r y h.mid
  have q₀ : (0:ℚ)<q := by exact_mod_cast h.mid
  have b : (y:ℚ)≤2*r*q := by
    have m := h.two
    have g : y≤2*r*q := Nat.le_of_mul_le_mul_right (by omega) h.last
    exact_mod_cast g
  have m : depth d y w ≤ ((r:ℚ)+1)*q := by
    unfold depth;linarith [Nat.cast_nonneg (α:=ℚ) x,Nat.cast_nonneg (α:=ℚ) z,
      Nat.cast_nonneg (α:=ℚ) w]
  have e : -(2/3)*((r:ℚ)+1)*depth d y w ≤ 3*q*(g r y q)^2/2+2*depth d y w*g r y q := by
    apply le_of_mul_le_mul_left _ q₀
    linarith only [sq_nonneg (3*q*g r y q+2*depth d y w),mul_le_mul_of_nonneg_right m L.le]
  have k : max 0 (depth d y w-16) ≤ depth d y w+w-16 :=
    max_le (by linarith) (by linarith [Nat.cast_nonneg (α:=ℚ) w])
  unfold reserve
  apply le_trans (mul_le_mul_of_nonneg_left k (by positivity))
  apply le_trans _ h.bound
  let u := depth d y w+w
  have u₀ : 16 ≤ u := big
  have H : u=(y:ℚ)-d/2 := by unfold u depth;ring
  have h₀ : 0≤(r:ℚ) := by positivity
  have uP : 0 ≤ u := by linarith
  by_cases a : (q:ℚ)≤u
  · have x₁ : (x:ℚ)≤12*r := by linarith [Nat.cast_nonneg (α:=ℚ) z]
    have X : 231/800*(r:ℚ)^2*u-21/5*(r:ℚ)^2 ≤ p*(g r x p)^2/2 := by
      have E := congrArg (fun k => (r:ℚ)*k) A
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p-7/20*r)),
        mul_le_mul_of_nonneg_left U (sq_nonneg (r:ℚ)),mul_le_mul_of_nonneg_left x₁ h₀,E,
        show u=depth d y w+w from rfl]
    have k1 : ((r:ℚ)+1)*r/4 ≤ 33/128*(r:ℚ)^2 := by
      linarith only [mul_le_mul_of_nonneg_left rr h₀]
    have k2 : (2/3)*((r:ℚ)+1) ≤ 11/512*(r:ℚ)^2 := by
      linarith only [rr,mul_le_mul_of_nonneg_left rr h₀]
    have c := mul_le_mul_of_nonneg_right k1 (sub_nonneg.mpr u₀)
    have D₂ := mul_le_mul_of_nonneg_right k2 uP
    have g : (2/3)*((r:ℚ)+1)*depth d y w ≤ (2/3)*((r:ℚ)+1)*u :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    linarith only [X,c,D₂,g,e,mul_le_mul_of_nonneg_left u₀ (sq_nonneg (r:ℚ)),sq_nonneg (r:ℚ)]
  · have q₁ : 16≤(q:ℚ) := by linarith
    have y₁ : (y:ℚ)≤12*r+q := by linarith
    have gy : 0≤g r y q := by
      apply nonneg_of_mul_nonneg_right _ q₀
      linarith only [q₁,B,y₁,mul_le_mul_of_nonneg_right rr (by linarith : 0 ≤ (q:ℚ)-16),rr]
    have k₁ := mul_le_mul_of_nonneg_left (show depth d y w+w-16 ≤ (q:ℚ)-16 by
      change u-16≤_;linarith) (show (0:ℚ)≤((r:ℚ)+1)*r/4 by positivity)
    have k₂ : ((r:ℚ)+1)*r/4 ≤ 33/128*(r:ℚ)^2 := by
      linarith only [mul_le_mul_of_nonneg_left rr h₀]
    have Q := mul_le_mul_of_nonneg_left (show (16:ℚ)≤q by exact q₁) (sq_nonneg (r:ℚ))
    have R := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rr h₀) q₀.le
    linarith only [k₁,mul_le_mul_of_nonneg_right k₂ (sub_nonneg.mpr q₁),Q,R,
      mul_nonneg L.le gy, mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p)),
      mul_nonneg q₀.le (sq_nonneg (g r y q-(r:ℚ)/3)),
      mul_le_mul_of_nonneg_left y₁ h₀,congrArg (fun k => (r:ℚ)*k) B,sq_nonneg (r:ℚ)]

theorem equalPay (eq : 2*q=3*t) (sm : depth d y w+w<16) (g₀ : g r y q<0) :
    0 ≤ boundary r d x y z p q w := by
  obtain ⟨rr,L,U,D⟩ := h.data
  have sm' : (y:ℚ)<d/2+16 := by unfold depth at sm;linarith
  have deg : (d:ℚ)=2*r*q-t := by
    have hh : d+t=2*r*q := by
      have := h.deg
      rw [mul_right_comm,eq]
      rw [this, Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_left t (show 1 ≤ 3*r by have := h.rank; omega))];ring
    have v : (d:ℚ)+t=2*r*q := by exact_mod_cast hh
    linarith
  have A := gap_eq r x h.prev
  have B := gap_eq r y h.mid
  have C := gap_eq r z h.last
  have lo : (9:ℚ)≤q := by exact_mod_cast (show 9≤q by rcases h.mul with a|a|a <;>omega)
  have f : (q:ℚ)≤t+4 := by exact_mod_cast (show q≤t+4 by rcases h.mul with a|a|a <;>omega)
  have f' : (t:ℚ)<q := by exact_mod_cast (show t<q by rcases h.mul with a|a|a <;>omega)
  have Y : -2 ≤ g r y q := by
    by_contra! e
    linarith only [mul_lt_mul_of_pos_left e (show (0:ℚ)<q by linarith),B,deg,sm',lo,
      Nat.cast_nonneg (α:=ℚ) t]
  have s : (x:ℚ)+y+z=d+q := by exact_mod_cast h.eq
  have u := gaps h.prev h.mid h.one
  have v := gaps h.mid h.last h.two
  have e : (p:ℚ)*(g r x p+g r y q)+w*(g r y q+g r z w)=
      ((p:ℚ)+w-q)*(r+g r y q)-(q-(t:ℚ)) := by linarith only [A,B,C,deg,s]
  have pu := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) u
  have wv := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) v
  have ge : q+1 ≤ p+w := by
    by_contra! no
    have a : (p:ℚ)+w≤q := by exact_mod_cast (show p+w≤q by omega)
    linarith only [pu,wv,e,f',mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a)
      (by linarith : 0 ≤ (r:ℚ)+g r y q)]
  have gp : (q:ℚ)+1 ≤ p+w := by exact_mod_cast ge
  have m : (26:ℚ) ≤ (p:ℚ)*(g r x p+g r y q)+w*(g r y q+g r z w) := by
    linarith only [e,f,rr,Y,mul_le_mul_of_nonneg_right
      (show (1:ℚ) ≤ (p:ℚ)+w-q by linarith) (show 0 ≤ (r:ℚ)+g r y q by linarith)]
  have T : 0 ≤ (r:ℚ)-(g r x p+g r y q) := by
    have h₁ : g r x p ≤ (r:ℚ) := by unfold g;simp;positivity
    linarith
  have E := mul_nonneg T pu
  have W := mul_nonneg (show 0≤2*((r:ℚ)+1-g r y q)-r/2 by linarith) wv
  have P := mul_le_mul_of_nonneg_left m (show (0:ℚ) ≤ r by positivity)
  have GX := congrArg (fun b => b*(g r x p+g r y q)) A
  have GZ := congrArg (fun b => b*g r y q) C
  have RZ := congrArg (fun b => b*(r:ℚ)) C
  have pos : (0:ℚ) ≤ y-(d:ℚ)/2 := by unfold depth at L;linarith [Nat.cast_nonneg (α:=ℚ) w]
  have J := mul_nonneg pos u
  have N : -32 ≤ depth d y w*g r y q := by
    linarith only [sm,mul_le_mul_of_nonneg_left Y L.le,Nat.cast_nonneg (α:=ℚ) w]
  unfold boundary half bond full
  unfold half
  unfold depth at N
  linarith only [P,E,W,J,GX,GZ,C,RZ,N,rr,
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r y q)),
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q)),
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (sq_nonneg (g r y q))]

theorem pay : reserve r (depth d y w) ≤ boundary r d x y z p q w := by
  by_cases a : 16 ≤ depth d y w+w
  · exact h.widePay a
  have sm := not_le.mp a
  unfold reserve
  rw [max_eq_left (by linarith [Nat.cast_nonneg (α:=ℚ) w] :
    depth d y w-16≤0),mul_zero]
  have S := h.bound
  have A := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p))
  have B := gap_eq r y h.mid
  by_cases z : 0≤g r y q
  · linarith only [S,A,mul_nonneg h.data.2.1.le z,
      mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q))]
  have z' := not_le.mp z
  by_cases eq : 2*q=3*t
  · exact h.equalPay eq sm z'
  have high : r*q < y := by
    have v := mul_neg_of_pos_of_neg (Nat.cast_pos (α:=ℚ) |>.mpr h.mid) z'
    exact_mod_cast (show (r:ℚ)*q<y by linarith)
  have l : 2*y<d+32 := by
    unfold depth at sm
    exact_mod_cast (show 2*(y:ℚ)<d+32 by linarith)
  have hh : 2*q < 3*t := by
    by_contra! n
    have m := Nat.mul_le_mul_left r (show 3*t+1≤2*q by omega)
    have rr := h.rank
    have hd := h.deg
    rw [←mul_assoc r 2,mul_comm r 2,mul_assoc] at m
    rcases h.mul with f|f|f <;> subst t <;>omega
  have k : 2*(r*q)+24≤d := by
    have m := Nat.mul_le_mul_left r (show 2*q+1≤3*t by omega)
    rw [mul_add,mul_one,←mul_assoc,mul_comm r 2,mul_assoc] at m
    have rr := h.rank
    have hd := h.deg
    rcases h.mul with f|f|f <;> subst t <;> omega
  have k' : 2*((r:ℚ)*q)+24≤d := by exact_mod_cast k
  have C : 3*q*g r y q+4*depth d y w ≤ 0 := by
    unfold depth at sm ⊢
    linarith only [k',B,sm,Nat.cast_nonneg (α:=ℚ) w]
  linarith only [S,A,mul_nonneg_of_nonpos_of_nonpos C z'.le]

end End
end E612.Odd.Cross.Short
