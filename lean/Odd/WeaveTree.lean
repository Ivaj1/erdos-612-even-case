import Odd.WeaveGeometry
import Odd.JointTree

/-! Dyadic covering, including ties between coordinates. Adapted from
PrismTree. The proofs for the six orderings share the same row array. -/
namespace E612.Odd.Weave.Rated
open E612.Odd.Adaptive
open Joint (ordered)
set_option maxHeartbeats 3000000
variable {ρ : Rates} {P : Book} {D : Data} {d i j k s h I J K b : ℕ}

def Turn (ρ : Rates) (P : Book) (D : Data) (i j k b : ℕ) :=
  Local ρ P D i j k b ∧ Local ρ P D j k i b ∧ Local ρ P D k i j b
def Possible (ρ : Rates) (P : Book) (D : Data) (i j k b : ℕ) :=
  Turn ρ P D i j k b ∧ Turn ρ P D i k j b

theorem Turn.rotate (q : Turn ρ P D i j k b) : Turn ρ P D j k i b :=
  ⟨q.2.1,q.2.2,q.1⟩
theorem Possible.rotate (q : Possible ρ P D i j k b) : Possible ρ P D j k i b :=
  ⟨q.1.rotate,q.2.rotate.rotate⟩
theorem Possible.swap (q : Possible ρ P D i j k b) : Possible ρ P D j i k b :=
  ⟨q.2.rotate.rotate,q.1.rotate⟩

theorem turn_ok (sz : Sound ρ) (hs : s ≤ 1) (hh : h ≤ 16) (hb : b ≤ 1)
    (ht : I+J+K+1+b=2848) (hm : i+j+k+(s+1)*h=2848)
    (hi : i ≤ I ∧ I < i+h) (hj : j ≤ J ∧ J < j+h) (hk : k ≤ K ∧ K < k+h)
    (x : S P I J K b = (rise (datum D i j s h):ℤ))
    (y : S P J K I b = (rise (datum D j k s h):ℤ))
    (z : S P K I J b = (rise (datum D k i s h):ℤ))
    (ok : turn ρ D i j k s h = true) : Turn ρ P D I J K b := by
  simp only [turn,Bool.and_eq_true] at ok
  obtain ⟨⟨u,v⟩,w⟩ := ok
  have a := u
  have c := v
  have e := w
  simp only [unitCheck,Bool.and_eq_true] at a c e
  exact ⟨unit_ok sz hs hh hb ht hm hi hj hk y e.1.1 u,
    unit_ok sz hs hh hb (by omega) (by omega) hj hk hi z a.1.1 v,
    unit_ok sz hs hh hb (by omega) (by omega) hk hi hj x c.1.1 w⟩

def Covers (ρ : Rates) (P : Book) (D : Data) (i j k _s h : ℕ) :=
  ∀ I J K b : ℕ, I ≤ J → J ≤ K → I+J+K+1+b=2848 → b ≤ 1 →
    i ≤ I ∧ I < i+h → j ≤ J ∧ J < j+h → k ≤ K ∧ K < k+h → Possible ρ P D I J K b

theorem leaf_ok (sz : Sound ρ) (anc : Anchor P) (hs : s ≤ 1) (hh : h ≤ 16)
    (hm : i+j+k+(s+1)*h=2848) (q : leaf ρ P D i j k s h = true) : Covers ρ P D i j k s h := by
  intro I J K b _ _ ht hb hi hj hk
  simp only [leaf,Bool.and_eq_true,Nat.beq_eq] at q
  obtain ⟨⟨⟨⟨⟨⟨sum,flat⟩,A⟩,B⟩,C⟩,u⟩,v⟩ := q
  obtain ⟨x,y⟩ := flat_ok anc hs hb ht hm hi hj hk (rise_bound _) (rise_bound _) flat
  have total := third P I J K b
  have z : S P K I J b = (rise (datum D k i s h):ℤ) := by omega
  exact ⟨turn_ok sz hs hh hb ht hm hi hj hk x y z u,
    turn_ok sz hs hh hb (by omega) (by omega) hi hk hj
      (by rw [S_swap P I J K,A,x]) (by rw [S_swap P K I J,C,z])
      (by rw [S_swap P J K I,B,y]) v⟩

theorem children (hs : s ≤ 1) (hm : i+j+k+(s+1)*(2*d)=2848)
    (x : Covers ρ P D (i+(1-s)*d) (j+s*d) (k+s*d) s d)
    (y : Covers ρ P D (i+s*d) (j+(1-s)*d) (k+s*d) s d)
    (z : Covers ρ P D (i+s*d) (j+s*d) (k+(1-s)*d) s d)
    (m : Covers ρ P D (i+s*d) (j+s*d) (k+s*d) (1-s) d) :
    Covers ρ P D i j k s (2*d) := by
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

theorem node_ok (sz : Sound ρ) (anc : Anchor P) {r z bits : ℕ} (hs : s ≤ 1) (hh : h ≤ 16) (he : h=2^r)
    (a : h ∣ i) (b : h ∣ j) (c : h ∣ k) (hm : i+j+k+(s+1)*h=2848)
    (q : node ρ P D bits r i j k s h z = true) : Covers ρ P D i j k s h := by
  induction r generalizing i j k s h z with
  | zero =>
    rw [pow_zero] at he
    subst h
    intro I J K u hij hjk ht hu hi hj hk
    rw [Rated.node,ite_eq_left (show i ≤ j ∧ j ≤ k by omega)] at q
    exact leaf_ok sz anc hs hh hm q I J K u hij hjk ht hu hi hj hk
  | succ r ih =>
    by_cases ord : i ≤ j ∧ j ≤ k
    case neg =>
      intro I J K u hij hjk ht hu hi hj hk
      exact False.elim (ord ⟨ordered a b (by omega),ordered b c (by omega)⟩)
    rw [Rated.node,ite_eq_left ord] at q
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

theorem sorted_ok (sz : Sound ρ) (anc : Anchor P) (r : Chart ρ P D 0 60) (hij : I ≤ J) (hjk : J ≤ K)
    (ht : I+J+K+1+s=2848) (hs : s ≤ 1) : Possible ρ P D I J K s := by
  let i := I/16
  let j := J/16
  let k := K/16
  let b := 177-i-j-k
  let l := 2*(j-i)+b
  have off : 176 ≤ i+j+k ∧ i+j+k ≤ 177 ∧ i ≤ j ∧ j ≤ k := by unfold i j k; omega
  have hb : b ≤ 1 := by unfold b; omega
  have m : i+j+k+1+b=178 := by unfold b; omega
  have hz := r i (by omega) (by omega) l (by omega) (by unfold l; omega)
  simp only [Rated.root] at hz
  rw [show i+l/2=j by unfold l; omega,show l%2=b by unfold l; omega,
      show 177-i-j-b=k by omega] at hz
  have a := node_ok sz anc hb (by decide : 16 ≤ 16) (by decide)
    (dvd_mul_right 16 i) (dvd_mul_right 16 j) (dvd_mul_right 16 k) (by omega) hz
  exact a I J K s hij hjk ht hs (by unfold i; omega) (by unfold j; omega) (by unfold k; omega)

theorem every (sz : Sound ρ) (anc : Anchor P) (r : Chart ρ P D 0 60) (ht : I+J+K+1+s=2848) (hs : s ≤ 1) :
    Possible ρ P D I J K s := by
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

end E612.Odd.Weave.Rated
