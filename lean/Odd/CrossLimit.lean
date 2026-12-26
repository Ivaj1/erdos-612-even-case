import Odd.CrossLocal
/-! A necessary test for a light-edge price. We even allow the price to
ignore windows without a six-layer completion at the specified rank. -/
namespace E612.Odd.Cross.Limit
open Mark Scalar
set_option maxHeartbeats 3200000
variable {r d L x y z R p q w : ℕ}

theorem round (hp : 0 < p) (hx : 0 < x) :
    0 < count x p ∧ x ≤ count x p*p ∧ count x p*p ≤ x+p := by
  have b := Nat.div_mul_le_self (x-1) p
  have c := (Nat.div_lt_iff_lt_mul hp).mp (show (x-1)/p < (x-1)/p+1 by omega)
  unfold count
  rw [Nat.add_mul,one_mul] at c ⊢
  refine ⟨Nat.succ_pos _,?_⟩
  omega

theorem seats (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (wide : x*q+y*p+2*p*q ≤ 2*r*p*q) : count x p+count y q ≤ 2*r := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
  have a := Nat.mul_le_mul_right q (round hp hx).2.2
  have b := Nat.mul_le_mul_right p (round hq hy).2.2
  calc
    _ = count x p*p*q+count y q*q*p := by ring
    _ ≤ (x+p)*q+(y+q)*p := Nat.add_le_add a b
    _ = x*q+y*p+2*p*q := by ring
    _ ≤ 2*r*p*q := wide
    _ = 2*r*(p*q) := by ring

theorem fit (hq : 0 < q) (hy : 0 < y)
    (a : count y q ≤ 2*r)
    (b : x ≤ (2*r-count y q)*p) (c : z ≤ (2*r-count y q)*w) :
    contact (2*r) x y z p q w := by
  refine ⟨a,?_⟩
  change y+(x-(2*r-count y q)*p)+(z-(2*r-count y q)*w) ≤ count y q*q
  rw [Nat.sub_eq_zero_of_le b,Nat.sub_eq_zero_of_le c,add_zero,add_zero]
  exact (round hq hy).2.1

structure Clear (r d L x y z R p q w : ℕ) : Prop extends Window r d L x y z R p q w where
  l : 0<L
  a : 0<x
  b : 0<y
  c : 0<z
  e : 0<R
  small : q≤d
  incoming : 2*(L+x)<d
  outgoing : 2*(z+R)<d
  slack : x*q+y*p+2*p*q ≤ 2*r*p*q
  spare : y*w+z*q+2*q*w ≤ 2*r*q*w

theorem Clear.rev (h : Clear r d L x y z R p q w) : Clear r d R z y x L w q p := by
  have a := h.left
  have b := h.eq
  have c := h.right
  have l := h.incoming
  have u := h.outgoing
  refine ⟨⟨h.last,h.mid,h.prev,by omega,by omega,by omega,?_,?_⟩,
    h.e,h.c,h.b,h.a,h.l,h.small,by omega,by omega,?_,?_⟩
  · rw [add_comm,mul_right_comm (2*r)]; exact h.two
  · rw [add_comm,mul_right_comm (2*r)]; exact h.one
  · rw [add_comm (z*q),mul_right_comm 2 w q,mul_right_comm (2*r)]; exact h.spare
  · rw [add_comm (y*p),mul_right_comm 2 q p,mul_right_comm (2*r)]; exact h.slack

theorem Clear.real (h : Clear r d L x y z R p q w) (hr : 2≤r) :
    Port.Occurs r d x y z p q w := by
  apply Port.realize hr
  have a := h.left
  have b := h.eq
  have c := h.right
  have l := h.incoming
  have u := h.outgoing
  have sm := h.small
  have A := seats h.prev h.mid h.a h.b h.slack
  have B := seats h.mid h.last h.b h.c h.spare
  have tx := round h.prev h.a
  have ty := round h.mid h.b
  have tz := round h.last h.c
  unfold Port.Frame
  dsimp only
  rw [show d+p-(x+y)=L by omega,show d+w-(y+z)=R by omega]
  have pay {X D i : ℕ} (e : X≤D) (f : 1 ≤ i) : X ≤ i*D :=
    le_trans e (by simpa using Nat.mul_le_mul_right D f)
  refine ⟨h.a,by omega,h.b,by omega,h.c,by omega,h.prev,h.mid,h.last,b,h.l,by omega,h.e,
    by omega,fit h.prev h.a (by omega) (pay (by omega) (by omega)) ?_,
    fit h.mid h.b (by omega) ?_ ?_,
    fit h.last h.c (by omega) ?_ (pay (by omega) (by omega))⟩
  · exact ty.2.1.trans (Nat.mul_le_mul_right _ (by omega))
  · exact tx.2.1.trans (Nat.mul_le_mul_right _ (by omega))
  · exact tz.2.1.trans (Nat.mul_le_mul_right _ (by omega))
  · exact ty.2.1.trans (Nat.mul_le_mul_right _ (by omega))

def Test (r d : ℕ) (F : ℕ → ℕ → ℚ) :=
  ∀ {L x y z R p q w}, Run r d L x y z R p q w → Port.Occurs r d x y z p q w →
    F R z - F x L ≤ 2*((r:ℚ)+1)*cost r 9 p q w

def diff (F : ℕ → ℕ → ℚ) (x z : ℕ) := F x z - F z x

variable {F : ℕ → ℕ → ℚ}
theorem advance (hr : 2≤r) (test : Test r d F) (h : Clear r d L x y z R p q w) :
    diff F R z - diff F x L ≤ 4*((r:ℚ)+1)*cost r 9 p q w := by
  have f := test ⟨h.toWindow,h.incoming,h.outgoing⟩ (h.real hr)
  have g := test ⟨h.rev.toWindow,h.rev.incoming,h.rev.outgoing⟩ (h.rev.real hr)
  unfold diff cost
  unfold cost at f g
  linarith only [f,g]

theorem span (hr : 2≤r) (test : Test r d F) (X Z : ℕ → ℕ) (N p q w : ℕ)
    (ok : ∀ i<N, ∃ y, Clear r d (Z i) (X i) y (Z (i+1)) (X (i+1)) p q w) :
    diff F (X N) (Z N) - diff F (X 0) (Z 0) ≤ N*(4*((r:ℚ)+1)*cost r 9 p q w) := by
  induction N with
  | zero => simp
  | succ n ih =>
    obtain ⟨_,h⟩ := ok n (by omega)
    have a := ih (fun i l => ok i (by omega))
    push_cast
    linarith only [a,advance hr test h]
end E612.Odd.Cross.Limit
