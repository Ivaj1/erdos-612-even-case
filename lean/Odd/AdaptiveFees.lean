import Odd.AdaptiveTree

namespace E612.Odd.Adaptive
set_option maxHeartbeats 1500000
variable {P : ℕ → ℕ} {i j k s p q : ℕ}

structure Triple where
  a : Fees
  b : Fees
  c : Fees

theorem choose_triple (P : ℕ → ℕ) (i j k s : ℕ) :
    ∃ t : Triple, Possible P i j k s → Turn P i j k s t.a t.b t.c := by
  by_cases h : Possible P i j k s
  · obtain ⟨f,g,e,z⟩ := h
    exact ⟨⟨f,g,e⟩,fun _ => z⟩
  exact ⟨⟨0,0,0⟩,fun a => (h a).elim⟩

noncomputable def pick (P : ℕ → ℕ) (i j k s : ℕ) :=
  Classical.choose (choose_triple P i j k s)

theorem pick_turn (h : Possible P i j k s) :
    Turn P i j k s (pick P i j k s).a (pick P i j k s).b (pick P i j k s).c :=
  Classical.choose_spec (choose_triple P i j k s) h

noncomputable def G (P : ℕ → ℕ) (i j k s : ℕ) : Fees :=
  fun p => max ((pick P i j k s).a p)
    (max ((pick P j k i s).c p) ((pick P k i j s).b p))

theorem G_limits (h : Possible P i j k s) : limits (G P i j k s) := by
  intro p hp hp'
  have := (pick_turn h).2.2.2.2.1 p hp hp'
  have := (pick_turn h.rotate).2.1.2.2.1 p hp hp'
  have := (pick_turn h.rotate.rotate).1.2.2.1 p hp hp'
  unfold G
  omega

theorem G_rule (h : Possible P i j k s) :
    Rule i j s (S P j k i s) (G P i j k s) (G P j k i s) := by
  have a := (pick_turn h).1
  have c := (pick_turn h.rotate).2.2
  have b := (pick_turn h.rotate.rotate).2.1
  refine ⟨a.1,a.2.1,G_limits h.rotate,?_⟩
  intro p q hp hp' hq hq' act
  have ea := a.2.2.2 p q hp hp' hq hq' act
  have eb := b.2.2.2 p q hp hp' hq hq' act
  have ec := c.2.2.2 p q hp hp' hq hq' act
  unfold G
  omega

noncomputable def correction (P : ℕ → ℕ) (x l v : ℤ) :=
  let i := x.toNat
  let j := (l/2).toNat
  let b := (l%2).toNat
  let k := 2847-i-j-b
  max 0 (min 902421 (G P i j k b v.toNat))

theorem corr_limits (P : ℕ → ℕ) (x l v : ℤ) :
    0 ≤ correction P x l v ∧ correction P x l v ≤ 902421 := by
  unfold correction
  simp only
  omega

theorem corr_eq (h : Possible P i j k s) (ht : i+j+k+1+s=2848) (hs : s ≤ 1)
    (hp : 1 ≤ p) (hp' : p ≤ 36) :
    correction P i (2*(j:ℤ)+s) p = G P i j k s p := by
  have bounds := G_limits h p hp hp'
  unfold correction
  simp only [Int.toNat_natCast]
  rw [show ((2*(j:ℤ)+s)/2).toNat=j by omega,show ((2*(j:ℤ)+s)%2).toNat=s by omega,
      show 2847-i-j-s=k by omega]
  omega

end E612.Odd.Adaptive
