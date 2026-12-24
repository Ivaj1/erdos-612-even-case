import Odd.MeshMasks

namespace E612.Odd.Mesh.Fast
open E612.Words
variable {p : Params} {T : Data p} {j l f k d b mask : ℕ}

theorem size_g (T : Data p) (j l u : ℕ) : T.g j l u ≤ 65535 := by
  unfold Data.g entry read
  omega

theorem size_rise (T : Data p) (hp : Fits p) (j l : ℕ) : T.rise j l ≤ 69631 := by
  unfold Data.rise Data.v read
  unfold Fits at hp; omega

theorem compare (hp : Fits p) (hk : k < size p) (hd : d ≤ 69631)
    (ht : test p mask (headWord T j l) (tailWord T j f) d = true)
    (active : flag mask k) :
    T.source j l (xp p k)+p.t*d ≤ T.g j f (yp p k)+yp p k*d := by
  have ha : Has (size p) (headWord T j l) (fun k => T.source j l (xp p k)) :=
    across_has p.cap _
  have hz : Has (size p) (tailWord T j f) (fun k => T.g j f (yp p k)) :=
    down_has p.cap _
  have hd₁ : ∀ i < size p, T.source j l (xp p i)+p.t*d < H := by
    intro i hi
    have := size_g T (src p j l) (2*j+l%2) (xp p i)
    have := Nat.mul_le_mul hp.2.2.1 hd
    unfold Data.source H; omega
  have hd₂ : ∀ i < size p, T.g j f (yp p i)+yp p i*d+1 < H := by
    intro i hi
    have := size_g T j f (yp p i)
    have := Nat.mul_le_mul (index_bounds hp hi).2.2.2 hd
    unfold H; omega
  unfold test C at ht
  rw [Nat.beq_eq,Nat.and_assoc] at ht
  by_contra! h
  exact clear ht hk (flag_and.mpr ⟨active,(flag_ge (ha.add (Has.const _ _))
    ((hz.add ((Y_has p).mul d)).add (Has.const _ 1)) hd₁ hd₂ hk).mpr h⟩)

theorem left_ok (hp : Fits p) (hk : k < size p) (hw : yp p k < p.t) :
    flag (ge (size p) (C p (p.t-1)) (Y p)) k :=
  (flag_ge (Has.const _ _) (Y_has p) (fun _ _ => by unfold H Fits at *; omega)
    (fun i hi => by have := index_bounds hp hi; unfold H; omega) hk).mpr (by omega)

theorem right_ok (hp : Fits p) (hk : k < size p) (hw : p.t < yp p k) :
    flag (ge (size p) (Y p) (C p (p.t+1))) k :=
  (flag_ge (Y_has p) (Has.const _ _) (fun i hi => by have := index_bounds hp hi; unfold H; omega)
    (fun _ _ => by unfold H Fits at *; omega) hk).mpr (by omega)

def Between (p : Params) (l w f b : ℕ) : Prop :=
  (w < p.t ∧ l ≤ f+2 ∧ f ≤ b ∧ b ≤ l) ∨
    (p.t < w ∧ l ≤ b ∧ b ≤ f ∧ f ≤ l+2) ∨ (w = p.t ∧ f = l ∧ b = l)

theorem local_step (hp : Fits p) (hk : k < size p) (hc : cell T j l = true)
    (active : flag (take p j l) k) (hf : f < width p j) (hb : Between p l (yp p k) f b) :
    T.source j l (xp p k)+p.t*T.rise j b ≤ T.g j f (yp p k)+yp p k*T.rise j b := by
  let L := take p j l &&& ge (size p) (C p (p.t-1)) (Y p)
  let R := take p j l &&& ge (size p) (Y p) (C p (p.t+1))
  let check := fun m a z => test p m (headWord T j l) (tailWord T j a) (T.rise j z)
  let step := fun m a z => check m a l && check m a z && check m a a
  change (check (take p j l) l l &&
    (if 1 ≤ l then step L (l-1) l else true) &&
    (if 2 ≤ l then step L (l-2) (l-1) else true) &&
    (if l+1 < width p j then step R (l+1) l else true) &&
    (if l+2 < width p j then step R (l+2) (l+1) else true)) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨zero,l₁⟩,l₂⟩,r₁⟩,r₂⟩ := hc
  suffices ∃ m, flag m k ∧ check m f b = true by
    obtain ⟨m,hm,ht⟩ := this
    exact compare hp hk (size_rise T hp j b) ht hm
  have useStep : ∀ {m a}, flag m k → step m f a = true → (b=l ∨ b=a ∨ b=f) →
      ∃ mask, flag mask k ∧ check mask f b = true := by
    intro m a hm h e
    simp only [step,Bool.and_eq_true] at h
    refine ⟨m,hm,?_⟩
    rcases e with rfl|rfl|rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  unfold Between at hb
  by_cases same : f=l
  · have eq : b=l := by omega
    rw [same,eq]
    exact ⟨_,active,zero⟩
  rcases hb with hl|hr|he
  · have mask : flag L k := flag_and.mpr ⟨active,left_ok hp hk hl.1⟩
    by_cases h : f=l-1
    · rw [ite_eq_left (by omega : 1 ≤ l),← h] at l₁
      exact useStep mask l₁ (by omega)
    · rw [ite_eq_left (by omega : 2 ≤ l),← show f=l-2 by omega] at l₂
      exact useStep mask l₂ (by omega)
  · have mask : flag R k := flag_and.mpr ⟨active,right_ok hp hk hr.1⟩
    by_cases h : f=l+1
    · rw [ite_eq_left (by omega : l+1 < width p j),← h] at r₁
      exact useStep mask r₁ (by omega)
    · rw [ite_eq_left (by omega : l+2 < width p j),← show f=l+2 by omega] at r₂
      exact useStep mask r₂ (by omega)
  · omega

end E612.Odd.Mesh.Fast
