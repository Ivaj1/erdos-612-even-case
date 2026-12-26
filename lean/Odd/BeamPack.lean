import Odd.BeamDiscrete

/-! Half-lattice verification of a whole rank block. -/
namespace E612.Odd.Cross.Strip.Fixed
set_option maxHeartbeats 2400000
variable {a b x z q p w : ℕ} {G : ℕ → ℕ → ℚ}

structure Front (a b x z q p w : ℕ) : Prop where
  xp : 0 < x
  zp : 0 < z
  lo : 7 ≤ q
  hi : q ≤ 36
  pos : 0 < den a b x z q
  pm : least x z q (den a b x z q) ≤ p
  wm : least z x q (den a b x z q) ≤ w
  pb : p ≤ 109
  wb : w ≤ 109
  sum : p+w = max (least x z q (den a b x z q) + least z x q (den a b x z q)) (floorSum q)
  ll : lit b (degree b) x (z+p-q)
  rr : lit b (degree b) z (x+w-q)

theorem Front.reverse (h : Front a b x z q p w) : Front a b z x q w p := by
  have eq : den a b z x q=den a b x z q := by unfold den;dsimp only;omega
  refine ⟨h.zp,h.xp,h.lo,h.hi,?_,?_,?_,h.wb,h.pb,?_,h.rr,h.ll⟩
  · rw [eq];exact h.pos
  · rw [eq];exact h.wm
  · rw [eq];exact h.pm
  · rw [eq,add_comm w p,add_comm (least z x q _)]
    exact h.sum

theorem useFront (h : Block a b G) (f : Front a b x z q p w) :
    Paid G a x (z+p-q) (x+w-q) z p q w :=
  h.front f.xp f.zp f.lo f.hi f.pos f.pm f.wm f.pb f.wb f.sum f.ll f.rr

theorem symmReach (a b x z : ℕ) : reach a b x z = reach a b z x := by
  unfold reach
  rw [show 14*(a:ℚ)-9-x-z=14*(a:ℚ)-9-z-x by ring,min_comm ((b-2*(x:ℚ)-z)/2)]
  congr 2 <;> ring

/-- Only one axis of slopes, one side of the diagonal for size and diagonal
slopes, and one order of the two outer widths for the hard inequalities. -/
structure Reduced (a b : ℕ) (G : ℕ → ℕ → ℚ) : Prop where
  hor : ∀ {i j : ℕ}, 0 < i → 0 < j →
    -43 ≤ 100*(half G (i+1) j-half G i j) ∧ 100*(half G (i+1) j-half G i j) ≤ 85
  diag : ∀ {i j : ℕ}, 0 < j → j ≤ i → 100*(half G i (j+1)-half G (i+1) j) ≤ 23
  size : ∀ {x L}, L ≤ x → 8*|half G x L| ≤ max 0 (reach a (degree a) x L-17)
  front : ∀ {x z q p w}, z ≤ x → Front a b x z q p w →
    Paid (half G) a x (z+p-q) (x+w-q) z p q w

theorem sign (G : ℕ → ℕ → ℚ) (x z : ℕ) : half G x z = -half G z x := by
  unfold half;split_ifs <;> first | omega | ring

theorem expand (h : Reduced a b G) : Block a b (half G) := by
  refine ⟨⟨fun i j => h.hor i j,?_,?_⟩,?_,?_⟩
  · intro i j hi hj
    rw [sign G i j,sign G i (j+1)]
    constructor <;> linarith [h.hor hj hi]
  · intro i j hi hj
    rcases le_total j i with e|e
    · exact h.diag hj e
    rw [sign G i (j+1),sign G (i+1) j]
    linarith only [h.diag hi e]
  · intro i j
    rcases le_total j i with e|e
    · exact h.size e
    rw [sign,abs_neg,symmReach]
    exact h.size e
  intro x z q p w l r m n o
  dsimp only
  intro i j k t y u v
  have f : Front a b x z q p w := ⟨l,r,m,n,o,i,j,k,t,y,u,v⟩
  rcases le_total z x with e|e
  · exact h.front e f
  have a := h.front e f.reverse
  unfold Paid at a ⊢
  rw [sign G (x+w-q) z,sign G x (z+p-q)]
  linarith only [a]

theorem halfAlt : half (alt G)=alt G := by
  funext i j;unfold half alt;split_ifs
  · rfl
  · ring
  · rw [show i=j by omega];ring

theorem reduce (h : Block a b G) : Reduced a b (alt G) := by
  constructor
  · intro i j hi hj
    rw [halfAlt]
    unfold alt
    constructor <;> linarith [h.hor hi hj,h.ver hj hi]
  · intro i j hj e
    rw [halfAlt]
    have hi := hj.trans_le e
    unfold alt;linarith [h.diag hi hj,h.diag hj hi]
  · intro i j _
    rw [halfAlt]
    have u := h.size i j
    have v := h.size j i
    rw [symmReach a (degree a) j i] at v
    unfold alt
    rw [abs_div,abs_of_pos (by decide : (0:ℚ)<2)]
    linarith only [u,v,abs_sub (G i j) (G j i)]
  intro x z q p w _ f
  have e := useFront h f
  have t := useFront h f.reverse
  rw [halfAlt]
  unfold Paid at e t ⊢
  unfold alt
  linarith only [e,t]

theorem reduced_iff : (∃ G, Block a b G) ↔ ∃ V, Reduced a b V :=
  ⟨fun ⟨_,h⟩ => ⟨_,reduce h⟩,fun ⟨_,h⟩ => ⟨_,expand h⟩⟩

/-- The transition tests always apply to the decoded price. No property
of the proposal code, the offsets or the raw bytes is trusted. -/
structure Tape where
  bits : ℕ
  data : ℕ

namespace Tape
def stop (a z : ℕ) := min (14*a-27-z) ((27*a-44-z)/2)
def offset (a z : ℕ) := ∑ j ∈ Finset.range (z-1), (stop a (j+1)-(j+1))
def field (u : Tape) (a z k : ℕ) : ℕ :=
  (u.data >>> (u.bits*(offset a z+k))) % (2^u.bits)

def raw (u : Tape) (a z n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, ((u.field a z k:ℚ)-2*(↑(43*a/100:ℕ):ℚ))

def price (u : Tape) (a x z : ℕ) : ℚ :=
  if 0 < z ∧ x ≤ stop a z then u.raw a z (x-z)/(2*a) else 0

theorem recover (u : Tape) (a z n : ℕ) (V : ℕ → ℚ) (e : V 0 = 0)
    (codes : ∀ i < n, (u.field a z i:ℚ) = V (i+1)-V i + 2*(↑(43*a/100:ℕ):ℚ)) :
    u.raw a z n = V n := by
  induction n with
  | zero => simp [raw,e]
  | succ n ih =>
    unfold raw
    rw [Finset.sum_range_succ,codes n (Nat.lt_succ_self _)]
    have h := ih (fun i hi => codes i (by omega))
    unfold raw at h
    rw [h];ring

theorem claim {u : Tape} {r d : ℕ} (h : Reduced a b (u.price a)) (ha : 193≤a)
    (l : a≤r) (k : r≤b) (hd : d=9*(3*r-1)) : Claim r d :=
  (expand h).claim ha l k hd
end Tape
end E612.Odd.Cross.Strip.Fixed
