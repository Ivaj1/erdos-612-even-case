import Odd.StripRange
import Odd.StripSlope

/-! A single lattice price for a closed interval of ranks. For fixed
outer widths, reduce the two noncentral excesses simultaneously. -/
namespace E612.Odd.Cross.Strip
set_option maxHeartbeats 4800000
variable {r d x y z p q w L R a b : ℕ} {G : ℕ → ℕ → ℚ}

def den (a b x z q : ℕ) :=
  let k := if q ≤ 13 then a else b
  2*k*q+x+z+9-(27*k+q)

def least (x z q D : ℕ) := max 1 (max (q+1-z) ((x*q+D-1)/D))

def floorSum (q : ℕ) := if q≤13 then 28-q else 0

def degree (r : ℕ) := 9*(3*r-1)

structure Block (a b : ℕ) (G : ℕ → ℕ → ℚ) : Prop extends Smooth G where
  size : ∀ x L, 8*|G x L| ≤ max 0 (reach a (degree a) x L-17)
  front : ∀ {x z q p w : ℕ}, 0 < x → 0 < z → 7 ≤ q → q ≤ 36 →
    0 < den a b x z q →
    let m := least x z q (den a b x z q)
    let n := least z x q (den a b x z q)
    m ≤ p → n ≤ w → p ≤ 109 → w ≤ 109 → p+w=max (m+n) (floorSum q) →
    lit b (degree b) x (z+p-q) → lit b (degree b) z (x+w-q) →
    Paid G a x (z+p-q) (x+w-q) z p q w

theorem least_le {D : ℕ} (h : 0<D) (hp : 0<p) (hz : q<z+p)
    (bound : x*q ≤ D*p) : least x z q D ≤ p := by
  refine max_le hp (max_le (by omega) ?_)
  rw [Nat.div_le_iff_le_mul h, Nat.mul_comm p D]
  omega

theorem least_pos (x z q D : ℕ) :
    0 < least x z q D ∧ q < z + least x z q D := by
  unfold least
  omega

namespace Path
variable (h : Path r d L x y z R p q w)
include h

theorem seven : 7≤q := by
  have hr := h.rank
  obtain ⟨_,e,f,_⟩ := h.basics
  by_contra! no
  have := Nat.mul_le_mul_left (2*r) (show q ≤ 6 by omega)
  omega

theorem budget (l : a≤r) (u : r≤b) :
    0 < den a b x z q ∧ least x z q (den a b x z q) ≤ p ∧
    least z x q (den a b x z q) ≤ w := by
  have eq := h.eq
  have hd := h.basics.1
  have f : 2*r*q ≤ y+den a b x z q := by
    unfold den
    split_ifs with k <;> dsimp only
    · have t := Nat.mul_le_mul_left (2*(r-a)) k
      rw [Nat.mul_sub,Nat.sub_mul] at t
      omega
    · have t := Nat.mul_le_mul_left (2*(b-r)) (show 14 ≤ q by omega)
      rw [Nat.mul_sub,Nat.sub_mul _ _ q] at t
      have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 u)
      omega
  have e₁ := h.one
  rw [mul_right_comm (2*r)] at e₁
  have e₂ := h.two
  have a₁ : x*q ≤ den a b x z q*p := by
    have := Nat.mul_le_mul_right p f
    rw [add_mul] at this
    omega
  have a₂ : z*q ≤ den a b x z q*w := by
    have := Nat.mul_le_mul_right w f
    rw [add_mul] at this
    omega
  obtain ⟨l₁,l₂,_,l₄⟩ := h.live
  have nz : 0 < den a b x z q := by
    by_contra! no
    rw [show den a b x z q=0 by omega,zero_mul] at a₁
    exact (Nat.not_lt.mpr a₁) (Nat.mul_pos l₂ h.mid)
  have := h.left
  have := h.right
  exact ⟨nz,least_le nz h.prev (by omega) a₁,least_le nz h.last (by omega) a₂⟩

theorem frontier : floorSum q ≤ p+w := by
  unfold floorSum
  split_ifs with l
  · by_contra! no
    have := (h.narrow (by omega)).1
    omega
  omega
end Path

theorem Smooth.lift (s : Smooth G) {P W : ℕ} (live : 0<x ∧ 0<z)
    (hp : P≤p) (hw : W≤w) (m : q < z+P) (n : q < x+W)
    (l : L+q=z+p) (u : R+q=x+w)
    (e : Paid G a x (z+P-q) (x+W-q) z P q W) :
    Paid G a x L R z p q w := by
  have f := (s.right (show 0<x+W-q by omega) live.2 (w-W)).2
  have g := (s.up live.1 (show 0<z+P-q by omega) (p-P)).2
  rw [show x+W-q+(w-W)=R by omega,Nat.cast_sub hw] at f
  rw [show z+P-q+(p-P)=L by omega,Nat.cast_sub hp] at g
  have px : (P:ℚ) ≤ p := by exact_mod_cast hp
  have wx : (W:ℚ) ≤ w := by exact_mod_cast hw
  have ff : G R z - G x L - (G (x+W-q) z - G x (z+P-q)) ≤ (p:ℚ)-P+(w:ℚ)-W := by
    linarith only [f,g,px,wx]
  unfold Paid at *
  linarith only [e,mul_le_mul_of_nonneg_left ff (Nat.cast_nonneg (α:=ℚ) a)]

theorem Block.pay (s : Block a b G) (ha : 193≤a) (l : a≤r) (u : r≤b)
    (h : Path r d L x y z R p q w) : Paid G a x L R z p q w := by
  have e := h.eq
  have el := h.left
  have er := h.right
  have ll : L+q=z+p := by omega
  have rr : R+q=x+w := by omega
  by_cases big : 110≤p ∨ 37≤q ∨ 110≤w
  · exact s.autoPaid ha h.prev h.seven h.last h.live ll rr big
  obtain ⟨nz,mp,mw⟩ := h.budget l u
  let m := least x z q (den a b x z q)
  let n := least z x q (den a b x z q)
  let total := max (m+n) (floorSum q)
  let P := max m (total-w)
  let W := total-P
  have b₁ : m≤p := mp
  have b₂ : n≤w := mw
  have st : floorSum q ≤ p+w := h.frontier
  have cut : m≤P ∧ n≤W ∧ P≤p ∧ W≤w ∧ P+W=total := by unfold W P total;omega
  have lm : q < z+m := (least_pos _ _ _ _).2
  have ln : q < x+n := (least_pos _ _ _ _).2
  obtain ⟨_,hx,hz,_⟩ := h.live
  apply s.toSmooth.lift ⟨hx,hz⟩ cut.2.2.1 cut.2.2.2.1 (by omega) (by omega) ll rr
  have i := h.incoming
  have j := h.outgoing
  have hd := h.deg
  unfold lit at i j
  exact s.front hx hz h.seven (by omega) nz cut.1 cut.2.1 (by omega) (by omega)
    cut.2.2.2.2 (by unfold lit degree;omega) (by unfold lit degree;omega)

end E612.Odd.Cross.Strip
