import Odd.PrismTree

namespace E612.Odd.Prism
open E612.Odd.Adaptive
open Joint (Spec Rule limits)
set_option maxHeartbeats 1500000
variable {ρ : Spec} {P : ℕ → ℕ} {i j k s p q : ℕ}

structure Triple where
  a : Fees
  b : Fees
  c : Fees

theorem choose_triple (ρ : Spec) (P : ℕ → ℕ) (i j k s : ℕ) :
    ∃ t : Triple, Possible ρ P i j k s → Turn ρ P i j k s t.a t.b t.c := by
  by_cases h : Possible ρ P i j k s
  · obtain ⟨f,g,e,z⟩ := h
    exact ⟨⟨f,g,e⟩,fun _ => z⟩
  exact ⟨⟨0,0,0⟩,fun a => (h a).elim⟩

noncomputable def pick (ρ : Spec) (P : ℕ → ℕ) (i j k s : ℕ) :=
  Classical.choose (choose_triple ρ P i j k s)

theorem pick_turn (h : Possible ρ P i j k s) :
    Turn ρ P i j k s (pick ρ P i j k s).a (pick ρ P i j k s).b (pick ρ P i j k s).c :=
  Classical.choose_spec (choose_triple ρ P i j k s) h

noncomputable def G (ρ : Spec) (P : ℕ → ℕ) (i j k s : ℕ) : Fees :=
  fun p => max ((pick ρ P i j k s).a p)
    (max ((pick ρ P j k i s).c p) ((pick ρ P k i j s).b p))

theorem G_limits (h : Possible ρ P i j k s) : limits ρ (G ρ P i j k s) := by
  intro p hp hp'
  have := (pick_turn h).1.2.2.2.2.1 p hp hp'
  have := (pick_turn h.rotate).1.2.1.2.2.1 p hp hp'
  have := (pick_turn h.rotate.rotate).1.1.2.2.1 p hp hp'
  unfold G
  omega

theorem G_rule (h : Possible ρ P i j k s) :
    Rule ρ i j s (S P j k i s) (G ρ P i j k s) (G ρ P j k i s) := by
  have a := (pick_turn h).1.1
  have c := (pick_turn h.rotate).1.2.2
  have b := (pick_turn h.rotate.rotate).1.2.1
  refine ⟨a.1,a.2.1,G_limits h.rotate,?_⟩
  intro p q hp hp' hq hq' act
  have ea := a.2.2.2 p q hp hp' hq hq' act
  have eb := b.2.2.2 p q hp hp' hq hq' act
  have ec := c.2.2.2 p q hp hp' hq hq' act
  unfold G
  omega

theorem G_band (h : Possible ρ P i j k s) : Band ρ k i j (S P i j k s) (G ρ P i j k s) := by
  intro w hw hwt diff act
  have a := (pick_turn h).2.1 w hw hwt diff act
  have c := (pick_turn h.rotate).2.2.2 w hw hwt diff act
  have b := (pick_turn h.rotate.rotate).2.2.1 w hw hwt diff act
  exact a.max (c.max b)

noncomputable def correction (ρ : Spec) (P : ℕ → ℕ) (x l v : ℤ) :=
  let i := x.toNat
  let j := (l/2).toNat
  let b := (l%2).toNat
  let k := 2847-i-j-b
  max 0 (min (ρ.budget:ℤ) (G ρ P i j k b v.toNat))

theorem corr_limits (ρ : Spec) (P : ℕ → ℕ) (x l v : ℤ) :
    0 ≤ correction ρ P x l v ∧ correction ρ P x l v ≤ (ρ.budget:ℤ) := by
  unfold correction
  simp only
  omega

theorem corr_eq (h : Possible ρ P i j k s) (ht : i+j+k+1+s=2848) (hs : s ≤ 1)
    (hp : 1 ≤ p) (hp' : p ≤ 36) :
    correction ρ P i (2*(j:ℤ)+s) p = G ρ P i j k s p := by
  have bounds := G_limits h p hp hp'
  unfold correction
  simp only [Int.toNat_natCast]
  rw [show ((2*(j:ℤ)+s)/2).toNat=j by omega,show ((2*(j:ℤ)+s)%2).toNat=s by omega,
      show 2847-i-j-s=k by omega]
  omega

end E612.Odd.Prism
