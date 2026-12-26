import Odd.AtlasCode
/-! Correctness of the rectangle pruning and of every branch of the certificate. -/
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 4200000
variable {s : Params} {a b c : Point} {t : Tail} {p q w l u k v n : ℕ}

theorem err_le (hl : l ≤ p) (hu : p ≤ u) (hk : k ≤ w) (hv : w ≤ v) :
    err1 p q w ≤ bump l u k v q := by
  refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
  · rw [show p*(2*q)=2*p*q by ring]
    exact tsub_le_tsub (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) hl)
  apply Nat.sub_le_iff_le_add.mpr
  have x := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hu)
  have y := Nat.mul_le_mul_left (3*w) hl
  have E : 2*u*q+3*(q-l)*(if l≤q then v else k) ≤ (2*u*q+3*(q-l)*(if l≤q then v else k))-(3*q*q+3*(l-q)*k)+(3*q*q+3*(l-q)*k) := le_tsub_add
  by_cases h : l ≤ q
  · rw [ite_eq_left h, Nat.sub_eq_zero_of_le h] at E ⊢
    have r := Nat.mul_le_mul_left (3*(q-l)) hv
    have e : 3*(q-l)*w+3*w*l=3*w*q := by
      rw [show 3*(q-l)*w=3*w*(q-l) by ring, ←mul_add,Nat.sub_add_cancel h]
    omega
  · rw [ite_eq_right h,Nat.sub_eq_zero_of_le (by omega : q ≤ l)] at E ⊢
    have r := Nat.mul_le_mul_left (3*(l-q)) hk
    have e : 3*(l-q)*w+3*w*q=3*w*l := by
      rw [show 3*(l-q)*w=3*w*(l-q) by ring, ←mul_add,Nat.sub_add_cancel (by omega)]
    omega

theorem no_bound {X Z : ℕ} (hl : l ≤ p) (hu : p ≤ u) (hk : k ≤ w) (hv : w ≤ v)
    (h : noAt s l u q (bump l u k v q) X Z=true) :
    H s*(p*(X+Z+2*q*unit))+unit*err1 p q w < H s*(p*(3*s.t*unit)+q*X) := by
  simp only [noAt,decide_eq_true_eq] at h
  have h1 := Nat.mul_le_mul_left unit (err_le (q:=q) hl hu hk hv)
  have h2 := Nat.mul_le_mul_left (H s) (Nat.mul_le_mul_right (X+Z+2*q*unit-3*s.t*unit) hu)
  have h3 := Nat.mul_le_mul_left (H s) (Nat.mul_le_mul_right (3*s.t*unit-(X+Z+2*q*unit)) hl)
  have h4 : 3*s.t*unit+(X+Z+2*q*unit-3*s.t*unit) = X+Z+2*q*unit+(3*s.t*unit-(X+Z+2*q*unit)) := by omega
  have h5 := congrArg (fun z => H s*(p*z)) h4
  simp only [mul_add (H s), mul_add p (3*s.t*unit), mul_add p (X+Z+2*q*unit)] at h5 h ⊢
  omega

structure Feasible (s : Params) (a b c : Point) (p q w : ℕ) : Prop where
  ne : p+w=q → 3*s.t<2*q
  dual : ∀ i j k, dualAt s p q w i j k a = true →
    dualAt s p q w i j k b = true → dualAt s p q w i j k c = true → False

theorem tree_sound (hd : t.d ≤ s.r*t.q) (ok : Feasible s a b c p q w)
    (fuel : ℕ) (hl : l ≤ p) (hu : p ≤ u) (hk : k ≤ w) (hv : w ≤ v)
    (h : tree s a b c t q fuel l u k v n = true) : test s t p q w := by
  induction fuel generalizing l u k v n with
  | zero => simp [tree] at h
  | succ fuel ih =>
    rw [tree] at h
    dsimp only at h
    split at h
    · exact higher hd (of_decide_eq_true h) hl le_rfl hk
    split at h
    · simp only [away,Bool.and_eq_true] at h
      exfalso
      apply ok.dual 1 0 0
      · simpa [dualAt] using no_bound hl hu hk hv h.1.1
      · simpa [dualAt] using no_bound hl hu hk hv h.1.2
      · simpa [dualAt] using no_bound hl hu hk hv h.2
    split at h
    · simp only [away,Bool.and_eq_true,swap] at h
      exfalso
      apply ok.dual 0 1 0
      · simpa [dualAt,add_comm a.x a.z] using no_bound hk hv hl hu h.1.1
      · simpa [dualAt,add_comm b.x b.z] using no_bound hk hv hl hu h.1.2
      · simpa [dualAt,add_comm c.x c.z] using no_bound hk hv hl hu h.2
    split at h
    · simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,separate] at h
      obtain ⟨⟨rfl,rfl⟩,h⟩ := h
      obtain rfl := le_antisymm hl hu
      obtain rfl := le_antisymm hk hv
      rcases h with ⟨h1,h2⟩|⟨⟨A,B⟩,C⟩
      · exact False.elim (not_lt.mpr h2 (ok.ne h1))
      · exact False.elim (ok.dual _ _ _ A B C)
    split at h
    · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      rcases le_or_gt p (n/8%64) with h|h
      · exact ih hl h hk hv h₁
      · exact ih h hu hk hv h₂
    · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      rcases le_or_gt w (n/8%64) with h|h
      · exact ih hl hu hk h h₁
      · exact ih hl hu h hv h₂

theorem rows_sound (hd : t.d ≤ s.r*t.q) (ok : Feasible s a b c p q w)
    (hp : 1≤p) (hw : 1≤w) (L : p<s.stop) (M : q<s.stop) (R : w<s.stop)
    (fuel : ℕ) (hq : l≤q) (h : rows s a b c t fuel l n=true) : test s t p q w := by
  induction fuel generalizing l n with
  | zero => simp [rows] at h
  | succ fuel ih =>
    rw [rows] at h
    split at h
    · simp only [Bool.or_eq_true,decide_eq_true_eq] at h
      exact higher hd (h.resolve_left (by omega)) hp hq hw
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases hq.eq_or_lt with rfl|e
    · exact tree_sound hd ok _ hp (by omega) hw (by omega) h₁
    exact ih e h₂

theorem full_test (h : valid s t=true) (ch : rows s a b c t 62 6 n=true)
    (ok : Feasible s a b c p q w) (hp : 1≤p) (hq : 6≤q) (hw : 1≤w) :
    test s t p q w := by
  by_cases e : s.stop≤p ∨ s.stop≤q ∨ s.stop≤w
  · exact unbounded h hp hq hw e
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact rows_sound h.1.1.1.2 ok hp hw (by omega) (by omega) (by omega) _ hq ch

end E612.Odd.Cross.Strip.Mesh
