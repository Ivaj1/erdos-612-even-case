import Odd.RimShift

/-! A constant exterior label. On leaving the triangle the preceding
label is in row zero. On returning only four slopes can intervene. -/
namespace E612.Odd.Rim
open Grid Mesh
open Hex (Plan elev)
open Joint (Sheet)
open Vary (Tariff)

structure Pad where
  q : ℕ
  top : ℕ
  low : ℕ

def FitsPad (ρ : Plan) (M : Tariff) (p : Pad) : Prop :=
  p.q ≤ ρ.s.budget ∧ ∀ i : Fin 36, let w := i.val
    3*ρ.s.t+3+ρ.offset ≤ 3*w+3*ρ.reach →
    ρ.s.t < w ∧ 0 ≤ M.toll w ∧ 1 ≤ Reserve.rate ρ w ∧
    (M.credit w:ℤ) ≤ ((w:ℤ)-ρ.s.t)*33423 ∧
    (p.top:ℤ)-p.q+M.credit w-M.toll w ≤ ((w:ℤ)-ρ.s.t)*33423 ∧
    (p.q:ℤ)+M.credit w-M.toll w ≤ ((w:ℤ)-ρ.s.t)*p.low

instance (ρ : Plan) (M : Tariff) (p : Pad) : Decidable (FitsPad ρ M p) := by
  unfold FitsPad; infer_instance

def Border {s : Joint.Spec} (T : Sheet s) (p : Pad) : Prop :=
  (∀ l u : ℤ, 0 ≤ l → l < 5695 → 1 ≤ u → u ≤ 36 → T.G 0 l u ≤ p.top) ∧
  (∀ j l : ℤ, 0 ≤ j → j < 2848 → -2 ≤ l → l ≤ 1 → (p.low:ℤ) ≤ 65536+slope T.P j l)

def charge (p : Pad) {s : Joint.Spec} (T : Sheet s) (m x y : ℤ) (u : ℕ) : ℤ :=
  if 0 ≤ y ∧ x+y < m*2848 then Hex.label T m x y u else p.q

theorem bounds {p : Pad} {s : Joint.Spec} (T : Sheet s) (h : p.q ≤ s.budget)
    (m x y : ℤ) (u : ℕ) : 0 ≤ charge p T m x y u ∧ charge p T m x y u ≤ s.budget := by
  unfold charge
  split
  · exact T.G_bounds _ _ _
  omega

def extra (E : Reserve.Extra) (j l : ℤ) (w : ℕ) : ℕ := if l < 0 then 0 else E j l w

variable {ρ : Plan} {r c e f u w : ℕ} {a b g : ℤ}

def val (p : Pad) (T : Sheet ρ.s) (r c e u : ℕ) (a b : ℤ) :=
  let m := Mesh.unit ρ.params r
  let x := Hex.trans ρ c a
  let y := Hex.trans ρ e b
  height T.P m x y + 8544*charge p T m x y u

def raw (p : Pad) (ρ : Plan) (T : Sheet ρ.s) (r c e f u w : ℕ) (b g : ℤ) :=
  val (ρ:=ρ) p T r c e u (-b-g) b - val (ρ:=ρ) p T r e f w b g -
    8544*65536*((w:ℤ)-ρ.s.t)

set_option maxHeartbeats 5000000 in
theorem point {p : Pad} (h : p.q ≤ ρ.s.budget) (T : Sheet ρ.s) (hp : Safe ρ) (hr : ρ.rank ≤ r)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w)
    (abc : a+b+g=0) :
    let m := unit ρ.params r
    let x := Hex.trans ρ c a
    let y := Hex.trans ρ e b
    let F := Hex.trans ρ f g
    let z := F-8544*(w-(ρ.s.t:ℤ))
    let A := charge p T m x y u
    let B := charge p T m y F w
    raw p ρ T r c e f u w b g = 8544*(A-B)-(elev T.P m y F-elev T.P m y z) ∧
    (36 ≤ w → raw p ρ T r c e f u w b g ≤ 0) := by
  let m := unit ρ.params r
  let x := Hex.trans ρ c a
  let y := Hex.trans ρ e b
  let F := Hex.trans ρ f g
  let K := (8544:ℤ)
  let z := F-K*(w-(ρ.s.t:ℤ))
  have hk : 0 < K := by unfold K; positivity
  have hm : 0 < m := unit_pos hp.1 hr
  have heq : x+y+z=m*(ρ.params.n:ℤ) := by
    have h₀ : 2 ≤ ρ.rank := hp.1.2.1
    have e₁ : (c:ℤ)+e+f = ρ.s.t*(3*(r:ℤ)-1)+w := by
      rw [← show (↑(3*r-1:ℕ):ℤ)=3*(r:ℤ)-1 by omega]
      exact_mod_cast eq
    unfold z F x y Hex.trans K m Mesh.unit
    simp only [Plan.params, Nat.cast_ofNat]
    linarith only [congrArg (fun q => q*(2848:ℤ)) e₁,abc]
  have dx : 0 < x%m := congruence (phase hp a c) hm
  have dy : 0 < y%m := congruence (phase hp b e) hm
  have dz : 0 < z%m := by
    apply congruence _ hm
    have e₁ : x%3=1 := phase hp a c
    have e₂ : y%3=1 := phase hp b e
    have e₃ : m*(ρ.params.n:ℤ) = 3*((3*(ρ.s.t:ℤ)*r+ρ.offset)*2848) := by
      unfold m Mesh.unit Plan.params; push_cast; ring
    omega
  have delta : F-z = K*((w:ℤ)-ρ.s.t) := by unfold z; omega
  have rot := rotate hm T.cyclic heq dx dy dz
  let A := charge p T m x y u
  let B := charge p T m y F w
  have identity : raw p ρ T r c e f u w b g =
      8544*(A-B)-(elev T.P m y F-elev T.P m y z) := by
    unfold raw val
    rw [show -b-g=a by omega]
    change height T.P m x y + K*A - (height T.P m y F + K*B) -
      K*65536*((w:ℤ)-ρ.s.t) = _
    rw [rot]
    unfold elev z K
    ring
  refine ⟨identity,?_⟩
  · have hA₀ : A ≤ ρ.s.budget := (bounds T h m x y u).2
    have hB₀ : 0 ≤ B := (bounds T h m y F w).1
    intro big
    rw [identity]
    unfold elev
    have ht := hp.2.1.2.1
    have hw₀ : 0 ≤ (w:ℤ)-ρ.s.t := by omega
    have pay := sum_lower T.P hm y z F 65536 33423 1 (by
        have := mul_nonneg hk.le hw₀; omega)
      (fun l _ _ => by simpa using (T.slope (y/m) l).1)
    have budget : (ρ.s.budget:ℤ) ≤ ((w:ℤ)-ρ.s.t)*33423 := by
      unfold Joint.Spec.budget; rw [Int.natCast_mul]
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [delta] at pay
    linarith only [pay,mul_le_mul_of_nonneg_left (hA₀.trans budget) hk.le,mul_nonneg hk.le hB₀]

end E612.Odd.Rim
