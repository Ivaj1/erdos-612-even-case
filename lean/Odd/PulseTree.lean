import Odd.PulseTile

/-! Any sorted unit triangle lies in a checked leaf. A parent and its four
children use offsets in units of the final fine grid. -/
namespace E612.Odd.Pulse
open E612.Odd.Adaptive
set_option maxHeartbeats 3000000
variable {ρ : Spec} {P : ℕ → ℕ} {d i j k s h I J K : ℕ}

theorem ordered (hi : h ∣ i) (hj : h ∣ j) (e : i < j+h) : i ≤ j := by
  by_contra! h'
  have := Nat.le_of_dvd (show 0 < i-j by omega) (Nat.dvd_sub hi hj)
  omega

theorem children (hs : s ≤ 1) (hm : i+j+k+(s+1)*(2*d)=2848)
    (x : Covers ρ P (i+(1-s)*d) (j+s*d) (k+s*d) s d)
    (y : Covers ρ P (i+s*d) (j+(1-s)*d) (k+s*d) s d)
    (z : Covers ρ P (i+s*d) (j+s*d) (k+(1-s)*d) s d)
    (m : Covers ρ P (i+s*d) (j+s*d) (k+s*d) (1-s) d) :
    Covers ρ P i j k s (2*d) := by
  intro I J K b hij hjk ht hb hi hj hk
  specialize x I J K b hij hjk ht hb
  specialize y I J K b hij hjk ht hb
  specialize z I J K b hij hjk ht hb
  specialize m I J K b hij hjk ht hb
  rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
  · simp only [Nat.sub_zero,zero_mul,one_mul,Nat.zero_add,add_zero] at x y z m hm
    by_cases h : i+d ≤ I
    · exact x (by omega) (by omega) (by omega)
    by_cases h' : j+d ≤ J
    · exact y (by omega) (by omega) (by omega)
    by_cases h'' : k+d ≤ K
    · exact z (by omega) (by omega) (by omega)
    exact m (by omega) (by omega) (by omega)
  · simp only [Nat.sub_self,zero_mul,one_mul,add_zero] at x y z m hm
    by_cases h : I < i+d
    · exact x (by omega) (by omega) (by omega)
    by_cases h' : J < j+d
    · exact y (by omega) (by omega) (by omega)
    by_cases h'' : K < k+d
    · exact z (by omega) (by omega) (by omega)
    exact m (by omega) (by omega) (by omega)

theorem node_ok (sz : Sized ρ) (anc : Anchor P) {r z : ℕ} (hs : s ≤ 1) (hh : h ≤ 16) (he : h=2^r)
    (a : h ∣ i) (b : h ∣ j) (c : h ∣ k) (hm : i+j+k+(s+1)*h=2848)
    (q : node ρ P r i j k s h z = true) : Covers ρ P i j k s h := by
  induction r generalizing i j k s h z with
  | zero =>
    rw [pow_zero] at he
    subst h
    intro I J K u hij hjk ht hu hi hj hk
    rw [Pulse.node,ite_eq_left (show i ≤ j ∧ j ≤ k by omega)] at q
    exact leaf_ok sz anc hs hh hm q I J K u hij hjk ht hu hi hj hk
  | succ r ih =>
    by_cases ord : i ≤ j ∧ j ≤ k
    case neg =>
      intro I J K u hij hjk ht hu hi hj hk
      exact False.elim (ord ⟨ordered a b (by omega),ordered b c (by omega)⟩)
    rw [Pulse.node,ite_eq_left ord] at q
    split at q
    · exact leaf_ok sz anc hs hh hm q
    have e : h=2*(h/2) := by rw [he,pow_succ]; omega
    have da : h/2 ∣ i := dvd_trans ⟨2,by omega⟩ a
    have db : h/2 ∣ j := dvd_trans ⟨2,by omega⟩ b
    have dc : h/2 ∣ k := dvd_trans ⟨2,by omega⟩ c
    have hv : h/2=2^r := by rw [he,pow_succ]; omega
    simp only [Bool.and_eq_true] at q
    obtain ⟨⟨⟨x,y⟩,z⟩,m⟩ := q
    rw [e] at hm ⊢
    apply children hs hm
    all_goals
      first | refine ih ?_ ?_ hv ?_ ?_ ?_ ?_ x | refine ih ?_ ?_ hv ?_ ?_ ?_ ?_ y |
        refine ih ?_ ?_ hv ?_ ?_ ?_ ?_ z | refine ih ?_ ?_ hv ?_ ?_ ?_ ?_ m
    all_goals
      first
      | exact dvd_add da (dvd_mul_left _ _)
      | exact dvd_add db (dvd_mul_left _ _)
      | exact dvd_add dc (dvd_mul_left _ _)
      | omega
      | rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> simp only [Nat.sub_zero,Nat.sub_self,
          zero_mul,one_mul,Nat.zero_add,add_zero] at hm ⊢ <;> omega

theorem sorted_ok (sz : Sized ρ) (anc : Anchor P) (r : Rows ρ P 60) (hij : I ≤ J) (hjk : J ≤ K)
    (ht : I+J+K+1+s=2848) (hs : s ≤ 1) : Possible ρ P I J K s := by
  let i := I/16
  let j := J/16
  let k := K/16
  let b := 177-i-j-k
  let l := 2*(j-i)+b
  have off : 176 ≤ i+j+k ∧ i+j+k ≤ 177 ∧ i ≤ j ∧ j ≤ k := by unfold i j k; omega
  have hb : b ≤ 1 := by unfold b; omega
  have m : i+j+k+1+b=178 := by unfold b; omega
  obtain ⟨z,hz⟩ := r i (by omega) l (by omega) (by unfold l; omega)
  unfold Pulse.root at hz
  rw [show i+l/2=j by unfold l; omega,show l%2=b by unfold l; omega,
      show 177-i-j-b=k by omega] at hz
  have a := node_ok sz anc hb (by decide : 16 ≤ 16) (by decide)
    (dvd_mul_right 16 i) (dvd_mul_right 16 j) (dvd_mul_right 16 k) (by omega) hz
  exact a I J K s hij hjk ht hs (by unfold i; omega) (by unfold j; omega) (by unfold k; omega)

theorem every (sz : Sized ρ) (anc : Anchor P) (r : Rows ρ P 60) (ht : I+J+K+1+s=2848) (hs : s ≤ 1) :
    Possible ρ P I J K s := by
  by_cases a : I ≤ J
  · by_cases b : J ≤ K
    · exact sorted_ok sz anc r a b ht hs
    by_cases c : I ≤ K
    · exact (sorted_ok sz anc r c (show K ≤ J by omega) (by omega) hs).rotate.rotate.swap
    exact (sorted_ok sz anc r (show K ≤ I by omega) a (by omega) hs).rotate
  by_cases b : I ≤ K
  · exact (sorted_ok sz anc r (show J ≤ I by omega) b (by omega) hs).swap
  by_cases c : J ≤ K
  · exact (sorted_ok sz anc r c (show K ≤ I by omega) (by omega) hs).rotate.rotate
  exact (sorted_ok sz anc r (show K ≤ J by omega) (show J ≤ I by omega) (by omega) hs).rotate.swap

end E612.Odd.Pulse
