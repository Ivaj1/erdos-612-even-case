import Odd.Barrier
import Odd.GraphTally

/-! Stronger necessary conditions on negative words, and estimates on
the actual layers of one connected graph with the specified minimum degree. -/
namespace E612.Odd.Discharge
open Scalar Finset

variable {r t n d : ℕ} {a u : ℕ → ℕ}

def length (r t n : ℕ) :=
  if n%3=0 then 5*(r*t)+2*r+37 ≤ 5*t+10*((n/3)*(t-1))
  else 3*(r*t)+17 ≤ t+4*(n*(t-1))

instance (r t n : ℕ) : Decidable (length r t n) := by unfold length; infer_instance

theorem necessary (b : Band r t d) (h : Word (2*r) d n a u) (bad : failed r t n a) :
    length r t n := by
  unfold length
  split
  next yes =>
    let s := n/3
    have e : n=3*s := by unfold s; omega
    have q := (show Word (2*r) d (3*s) a u by rwa [← e])
    exact distance b q (by rwa [← e])
  next no => exact other b h bad no

theorem positive_events (b : Band r t d) (h : Word (2*r) d n a u)
    (bad : failed r t n a) : 0 < tally d (cutoff t) n a u := by
  obtain ⟨lo,hi,dd⟩ := admissible b.rank b.bot b.top b.degree
  obtain ⟨i,hi,y,z⟩ := h.peak (le_trans (by decide) b.rank) b.degree bad lo hi dd
  have one : alarm d (cutoff t) a u i=1 := ite_eq_left ⟨y,z⟩
  unfold tally
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_range.mpr hi,by rw [one];omega⟩

theorem restrictions (b : Band r t d) (h : Word (2*r) d n a u) (bad : failed r t n a) :
    let H := tally d (cutoff t) n a u
    0 < H ∧ 3*H < n ∧ 8+t*H ≤ (5*(r*t)+t-6)*(n-3*H) := by
  have p := positive_events b h bad
  have e := pack b h (cutoff t)
  unfold failed at bad
  dsimp only
  refine ⟨p,?_,by omega⟩
  by_contra! no
  rw [Nat.sub_eq_zero_of_le no,mul_zero] at e
  omega

theorem zeroFree (b : Band r t d) (h : Word (2*r) d n a u) (bad : failed r t n a)
    (i : ℕ) : ¬Tiling r t a u i n 0 := by
  intro cover
  have e := holes b h bad cover
  rw [mul_zero] at e
  omega

structure Residual (r t d n : ℕ) (a : ℕ → ℕ) : Prop where
  original : candidate r t d n a
  travel : length r t n
  visits : ∀ i, ∃ j < n, 5*a (i+2+3*j)+r < 5*r*t
  density :
    let H := tally d (cutoff t) n a (excess d n a)
    0 < H ∧ 3*H < n ∧ 8+t*H ≤ (5*(r*t)+t-6)*(n-3*H)
  switch : ∀ i, ¬Tiling r t a (excess d n a) i n 0

theorem exact_iff (b : Band r t d) :
    ¬Claim r d ↔ ∃ n a, Residual r t d n a := by
  rw [search_iff b.rank b.bot b.top b.degree]
  constructor
  · rintro ⟨n,a,h⟩
    exact ⟨n,a,h,necessary b h.word h.bad,drop b h.word.triple (h.bad.triple h.word.pa),
      restrictions b h.word h.bad,zeroFree b h.word h.bad⟩
  rintro ⟨n,a,h⟩
  exact ⟨n,a,h.original⟩

section Graph
open Erdos612
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem graph (b : Band r t d) (hc : G.Connected) (hk : G.CliqueFree (2*r+1))
    (hδ : G.minDegree=d) :
    ∃ x : V, (let H := events G x d (cutoff t)
      8*(r*t*(G.diam+1))+t*H ≤ 8*Fintype.card V+(5*(r*t)+t-6)*(G.diam+1-3*H)) ∧
      (r*t*(G.diam+1) ≤ Fintype.card V ∨ length r t (G.diam+1)) ∧
      (∀ i j, Tiling r t (levels G x) (excess d (G.diam+1) (levels G x)) i (G.diam+1) j →
       12*(r*t*(G.diam+1)) ≤ 12*Fintype.card V+5*(r*t)*j) := by
  obtain ⟨x,y,w,hw,geo⟩ := exists_diametral_walk G hc
  have h := bfs_word G x hc hk hδ (fun _ hi => bfsLayer_nonempty_of_diametral w hw geo hi)
  refine ⟨x,?_,?_,?_⟩
  · rw [← Scalar.order G x hc]
    exact pack b h _
  · rw [← Scalar.order G x hc]
    exact or_iff_not_imp_left.mpr fun no => necessary b h (lt_of_not_ge no)
  intro i j cover
  rw [← Scalar.order G x hc]
  exact bound b h cover

theorem two (b : Band r t d) (hc : G.Connected) (hk : G.CliqueFree (2*r+1))
    (hδ : G.minDegree=d) (x : V) (live : ∀ i ≤ G.diam, (bfsLayer G x i).Nonempty)
    {i j : ℕ} (cover : Tiling r t (levels G x) (excess d (G.diam+1) (levels G x)) i (G.diam+1) j)
    (few : j ≤ 2) : r*t*G.diam ≤ Fintype.card V := by
  have e := bound b (bfs_word G x hc hk hδ live) cover
  rw [Scalar.order G x hc] at e
  linarith only [e,Nat.mul_le_mul_left (r*t) few,Nat.zero_le (r*t)]

end Graph
end E612.Odd.Discharge
