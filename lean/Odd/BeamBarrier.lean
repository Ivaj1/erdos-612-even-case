import Odd.BeamNine

/-! A rational path separating the derivative tests from the discrete problem.
No assumption that intermediate points lie on the graph lattice. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam.Barrier
open E612.Odd.Cross
set_option maxHeartbeats 2600000
variable {s : Spec} {fs : List T} {x z u v l a b : ℚ} {p q w : ℕ}

def m : Params := ⟨9,287,60⟩

theorem shrink (e : ℕ) {L N F : ℚ} (hl : 0≤L) (hb : L≤N)
    (h : 0 ≤ N*F+e) : 0 ≤ L*F+e := by
  rcases le_total 0 F with t|t
  · exact add_nonneg (mul_nonneg hl t) (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonpos_right hb t,h]

theorem lower (k : Nine s) (hr : s.cfg.r ≤ 287) {y : V} (h : Pass m y p q w) :
    Pass s.cfg y p q w := by
  have E : (H s.cfg:ℚ) ≤ H m := by
    exact_mod_cast (show H s.cfg ≤ H m by unfold H m;dsimp;omega)
  have f : minQ s.cfg=minQ m := by simp [minQ,k.t,m]
  refine ⟨h.prev, f.symm ▸ h.mid,h.last,?_,?_,?_,?_⟩
  · rw [k.t];exact h.ne
  · unfold G; rw [k.t]
    exact shrink _ (Nat.cast_nonneg _) E h.one
  · unfold G; rw [k.t]
    exact shrink _ (Nat.cast_nonneg _) E h.two
  · unfold J; rw [k.t]
    exact shrink _ (Nat.cast_nonneg _) E h.joint

theorem convex (i : Pass m (loc x z) p q w) (j : Pass m (loc u v) p q w)
    (lo : 0≤l) (hi : l≤1) :
    Pass m (loc (arc x u l) (arc z v l)) p q w := by
  refine ⟨i.prev,i.mid,i.last,i.ne,?_,?_,?_⟩
  · have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hi) i.one) (mul_nonneg lo j.one)
    simp only [G,loc,arc] at h ⊢
    convert h using 1;ring
  · have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hi) i.two) (mul_nonneg lo j.two)
    simp only [G,loc,arc] at h ⊢
    convert h using 1;ring
  · have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hi) i.joint) (mul_nonneg lo j.joint)
    simp only [J,loc,arc] at h ⊢
    convert h using 1;ring

def gate (x z : ℚ) (p q w : ℕ) : Bool :=
  decide (1≤p ∧ minQ m≤q ∧ 1≤w ∧ (p+w=q → 3*m.t<2*q) ∧
    0≤G m x z p q w ∧ 0≤G m z x w q p ∧ 0≤J m x z p q w)
theorem gate_ok (h : gate x z p q w = true) : Pass m (loc x z) p q w := by
  rw [gate,decide_eq_true_eq] at h
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact ⟨a,b,c,d,e,f,g⟩

structure Hop where
  u : ℚ
  v : ℚ
  k : ℚ
  p : ℕ
  q : ℕ
  w : ℕ

namespace Hop
variable (j : Hop)
def fee : ℚ := cost 287 9 j.p j.q j.w
def ok (x z : ℚ) : Bool := gate x z j.p j.q j.w && gate j.u j.v j.p j.q j.w &&
  decide (0≤x ∧ 0≤z ∧ 0≤j.u ∧ 0≤j.v ∧ 0≤j.k ∧
    j.u-x=j.k*((j.w:ℚ)-j.q) ∧ j.v-z=j.k*((j.q:ℚ)-j.p) ∧
    (0≤j.fee ∨ (x+z<66/5 ∧ j.u+j.v<66/5)))

theorem angle (k : Nine s) (hr : s.cfg.r ≤ 287) (hj : j.ok x z = true)
    (lo : 0≤l) (hi : l≤1)
    (c : guard s.cfg (loc (arc x j.u l) (arc z j.v l)) a b) :
    287*(a*(j.u-x)+b*(j.v-z)) ≤ j.k*j.fee := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hj
  obtain ⟨⟨h₁,h₂⟩,_,_,_,_,hk,ex,ez,cost_ok⟩ := hj
  rcases c with c|⟨out,rfl,rfl⟩
  · have h := c (lower k hr (convex (gate_ok h₁) (gate_ok h₂) lo hi))
    rw [k.t] at h
    have rr : 0 < (s.cfg.r:ℚ) := by
      exact_mod_cast (show 0<s.cfg.r by have := k.rank;omega)
    have h' := (le_max_left _ _).trans (h.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr : (s.cfg.r:ℚ)≤287)
        (nonneg_of_mul_nonneg_right ((le_max_right _ _).trans h) rr)))
    have hh : 287*(a*((j.w:ℚ)-j.q)+b*((j.q:ℚ)-j.p)) ≤ j.fee := by
      unfold fee cost
      push_cast at h' ⊢
      linarith only [h']
    rw [ex,ez]
    convert mul_le_mul_of_nonneg_left hh hk using 1
    ring
  · simp only [zero_mul,add_zero,mul_zero]
    apply mul_nonneg hk
    rcases cost_ok with e|⟨one,two⟩
    · exact e
    simp only [loc,arc] at out
    rcases lo.eq_or_lt with e|e
    · rw [←e] at out;linarith only [one,out,k.outer]
    linarith only [out,k.outer,mul_le_mul_of_nonneg_left one.le (sub_nonneg.mpr hi),
      mul_lt_mul_of_pos_left two e]

theorem along (k : Nine s) (hr : s.cfg.r ≤ 287) (hj : j.ok x z = true)
    {P : ℚ → ℚ → ℚ} {d e : ℚ} (tr : Walk s.cfg P x z j.u j.v d e) :
    287*(point P x z j.u j.v e-point P x z j.u j.v d) ≤ (e-d)*(j.k*j.fee) := by
  induction tr with
  | @piece l u a b lo ord hi ctl tang =>
    rw [tang]
    convert mul_le_mul_of_nonneg_left (j.angle k hr hj lo (ord.trans hi) ctl)
      (sub_nonneg.mpr ord) using 1
    ring
  | join _ _ one two => linarith only [one,two]
end Hop

def checks (x z : ℚ) : List Hop → Bool
  | [] => decide (x=z ∧ 0≤z ∧ x+z≤80)
  | j::js => j.ok x z && checks j.u j.v js

def bill : List Hop → ℚ
  | [] => 0
  | j::js => j.k*j.fee + bill js

theorem spend (k : Nine s) (hr : s.cfg.r≤287) (h : Surface s fs)
    {js : List Hop} (ok : checks x z js = true) :
    -(287*pot fs x z) ≤ bill js := by
  induction js generalizing x z with
  | nil =>
    simp only [checks,decide_eq_true_eq] at ok
    obtain ⟨rfl,a,b⟩ := ok
    have hy : inside (loc x x) := ⟨a,le_rfl,b⟩
    have eq : pot fs x x=0 := (h.sheet.direct hy).trans (h.sheet.diag hy rfl)
    simp [bill,eq]
  | cons j js ih =>
    rw [checks,Bool.and_eq_true] at ok
    have y := ok.1
    simp only [Hop.ok,Bool.and_eq_true,decide_eq_true_eq] at y
    obtain ⟨_,a,b,c,d,_⟩ := y
    have step := j.along k hr ok.1 (h.sheet.walk a b c d)
    simp only [point,arc,sub_self,sub_zero,one_mul,zero_mul,zero_add,add_zero] at step
    rw [bill]
    linarith only [step,ih ok.2]
end E612.Odd.Cross.Strip.Mesh.Beam.Barrier
