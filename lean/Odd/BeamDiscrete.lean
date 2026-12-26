import Odd.StripBlock

/-! Exact displacement and reflection. A certificate can use just one half
of the lattice. The second application of a move uses the reflected *window*,
so this operation imposes no symmetry assumption on the initial prices. -/
namespace E612.Odd.Cross.Strip.Fixed
open E612.Odd.Cross
set_option maxHeartbeats 3200000
variable {r d x L y z R p q w : ℕ} {F : ℕ → ℕ → ℚ}

theorem reflected (h : Strip.Run r d L x y z R p q w) :
    Strip.Run r d R z y x L w q p := by
  refine ⟨⟨h.last,h.mid,h.prev,?_,?_,?_,?_,?_⟩,flip.mp h.outgoing,flip.mp h.incoming,
    h.live.2.2.2,h.live.2.2.1,h.live.2.1,h.live.1⟩
  · have := h.right;omega
  · have := h.eq;omega
  · have := h.left;omega
  · simpa only [add_comm,mul_right_comm (2*r)] using h.two
  · simpa only [add_comm,mul_right_comm (2*r)] using h.one

def alt (F : ℕ → ℕ → ℚ) (x L : ℕ) := (F x L-F L x)/2

theorem pair (h : Valid r d F) (v : Strip.Run r d L x y z R p q w) :
    alt F R z-alt F x L ≤ 2*((r:ℚ)+1)*cost r 9 p q w := by
  have a := h.move v
  have b := h.move (reflected v)
  rw [show cost r 9 w q p = cost r 9 p q w by unfold cost;ring] at b
  unfold alt;linarith

theorem symmetric (h : Valid r d F) : Valid r d (alt F) := by
  refine ⟨h.rank,h.deg,?_,fun v => pair h v⟩
  intro i j
  have u := abs_le.mp (h.size i j)
  have f := abs_le.mp (h.size j i)
  have e : reach r d j i=reach r d i j := by
    unfold reach
    rw [show 14*(r:ℚ)-9-j-i=14*(r:ℚ)-9-i-j by ring,min_comm ((d-2*(j:ℚ)-i)/2)]
    congr 2 <;> ring
  rw [e] at f
  unfold alt;rw [abs_le]
  constructor <;> linarith

def half (G : ℕ → ℕ → ℚ) (x L : ℕ) :=
  if L < x then G x L else if x < L then -G L x else 0

theorem half_iff : (∃ F, Valid r d F) ↔ (∃ G, Valid r d (half G)) := by
  constructor
  · rintro ⟨F,u⟩
    refine ⟨alt F,?_⟩
    have e : half (alt F)=alt F := by
      funext i j;unfold half alt;split_ifs
      · rfl
      · ring
      · rw [show i=j by omega];ring
    rw [e];exact symmetric u
  · rintro ⟨G,u⟩;exact ⟨_,u⟩

theorem forced (h : Valid r (degree r) F) (far : 27*r≤2*x+L+43) :
    alt F x L = 0 := by
  have hd : (degree r:ℚ)≤2*x+L+34 := by
    exact_mod_cast (show degree r ≤ 2*x+L+34 by unfold degree;omega)
  have cap := (symmetric h).size x L
  have u : reach r (degree r) x L ≤ 17 := by
    unfold reach
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  rw [reserve,max_eq_left (sub_nonpos.mpr u),mul_zero] at cap
  exact abs_nonpos_iff.mp cap

structure Step where
  p : ℕ
  q : ℕ
  w : ℕ

def test (r L x y z R p q w : ℕ) : Bool :=
  let d := degree r
  decide (0<p ∧ 0<q ∧ 0<w ∧ L+x+y=d+p ∧ x+y+z=d+q ∧ y+z+R=d+w ∧
    x*q+y*p≤2*r*p*q ∧ y*w+z*q≤2*r*q*w ∧ lit r d L x ∧ lit r d z R ∧
    0<L ∧ 0<x ∧ 0<z ∧ 0<R)

theorem run (e : test r L x y z R p q w = true) : Strip.Run r (degree r) L x y z R p q w := by
  simp only [test,decide_eq_true_eq] at e
  obtain ⟨a,b,c,i,j,k,s,t,u,v,l⟩ := e
  exact ⟨⟨a,b,c,i,j,k,s,t⟩,u,v,l⟩

def good (r x L : ℕ) : List Step → Bool
  | [] => x==L
  | j::js =>
    let z := L+j.q-j.p
    let R := x+j.w-j.q
    test r L x (degree r+j.p-(x+L)) z R j.p j.q j.w && good r R z js

def total (r : ℕ) : List Step → ℚ
  | [] => 0
  | j::js => cost r 9 j.p j.q j.w + total r js

theorem sum (h : Valid r (degree r) F) {js : List Step} (ok : good r x L js = true) :
    -alt F x L ≤ 2*((r:ℚ)+1)*total r js := by
  induction js generalizing x L with
  | nil =>
    simp only [good,beq_iff_eq] at ok
    simp [alt,ok,total]
  | cons j js ih =>
    simp only [good,Bool.and_eq_true] at ok
    rw [total]
    linarith only [pair h (run ok.1),ih ok.2]

theorem must (h : Valid r (degree r) F) {js : List Step} (ok : good r x L js = true)
    (neg : total r js < 0) : 0 < alt F x L := by
  have t := mul_neg_of_pos_of_neg (show 0<2*((r:ℚ)+1) by positivity) neg
  linarith only [sum h ok,t]
end E612.Odd.Cross.Strip.Fixed
