import Odd.PortFrame

/-! Translate widths to a common reference rank H. A transition at r
is included exactly when it occurs in a bounded word of period six. -/
namespace E612.Odd.Port
open Scalar Finset Circuit
set_option maxHeartbeats 1500000
abbrev Letter := ℕ × ℕ
abbrev Rate := Letter → Letter → ℝ
variable {r d t H L : ℕ} {a b c : Letter}

def Active (H r t : ℕ) (a b c : Letter) :=
  let v := (H-r)*t
  r ≤ H ∧ v<a.1 ∧ v<b.1 ∧ v<c.1 ∧
  Occurs r (t*(3*r-1)) (a.1-v) (b.1-v) (c.1-v) a.2 b.2 c.2

def Pays (H t : ℕ) (P : Rate) (a b c : Letter) :=
  P a b + (↑(H*t) : ℝ) ≤ P b c + (b.1 : ℝ)

def Good (H r t : ℕ) (P : Rate) := ∀ a b c, Active H r t a b c → Pays H t P a b c

def Common (L H t : ℕ) := ∃ P, ∀ r, L ≤ r → r ≤ H → Good H r t P

private def bounded (d x : ℕ) : Fin (2*d+1) := ⟨min x (2*d),by omega⟩

theorem necessary (h : Band r t d) (yes : Claim r d) (H : ℕ) : ∃ P, Good H r t P := by
  classical
  obtain ⟨A,rev,ok⟩ := (dual h).mp yes
  let S (x p y q : ℕ) : Code t :=
    if e : ∃ i : Code t, Seam r x p y q i then e.choose else 0
  have se (x p y q) (e : ∃ i : Code t, Seam r x p y q i) : Seam r x p y q (S x p y q) := by
    unfold S;rw [dite_eq_left e];exact e.choose_spec
  let node (x p y q : ℕ) : Node d t := (bounded d x,bounded d y,S x p y q)
  let v := (H-r)*t
  refine ⟨fun a b => (A (node (a.1-v) a.2 (b.1-v) b.2) : ℝ)/2,?_⟩
  rintro a b c ⟨hr,_,hb,_,e⟩
  rw [← h.degree] at e
  obtain ⟨g,u,W,bd,ea,eb,ec,ep,eq,ew⟩ := e
  obtain ⟨T,_,mt⟩ := marks h W
  have l := se _ _ _ _ ⟨_,mt 1⟩
  have s := se _ _ _ _ ⟨_,mt 2⟩
  let X := node (g 1) (u 1) (g 2) (u 2)
  let Y := node (g 2) (u 2) (g 3) (u 3)
  have ex : cost X=g 1 := min_eq_left (bd _)
  have ax : ahead X=g 2 := min_eq_left (bd _)
  have ey : cost Y=g 2 := ax
  have ay : ahead Y=g 3 := min_eq_left (bd _)
  have tr : edge r X Y := by
    unfold edge
    rw [ex,ax,ey,ay,W.eq 1,Nat.add_sub_cancel_left]
    refine ⟨rfl,W.live _,W.live _,W.live _,W.full _,(W.contacts 1).1,l.2.1,s.1,?_⟩
    change g 2+pay r (g 2) (u 2) (g 1) (S (g 1) (u 1) (g 2) (u 2)).rev+
      pay r (g 2) (u 2) (g 3) (S (g 2) (u 2) (g 3) (u 3)) ≤ _
    rw [l.2.2.2,s.2.2.1]
    exact (W.contacts 1).2
  have v₁ := ok X Y tr
  rw [rev,ax] at v₁
  have v₂ : -(A X : ℝ)+(A Y : ℝ)+2*(g 2 : ℝ) ≥ 2*(↑(r*t) : ℝ) := by exact_mod_cast v₁
  have ht : H*t = r*t+v := by unfold v;rw [← Nat.add_mul,Nat.add_sub_of_le hr]
  have bt : b.1 = g 2+v := by rw [eb];unfold v;omega
  unfold Pays
  dsimp only
  unfold v
  rw [← ea,← eb,← ec,← ep,← eq,← ew]
  change (A X : ℝ)/2+_ ≤ (A Y : ℝ)/2+_
  rw [ht,bt,Nat.cast_add,Nat.cast_add]
  linarith only [v₂]

theorem sufficient (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1))
    (top : r ≤ H) (P : Rate) (ok : Good H r t P) : Claim r d := by
  by_contra no
  obtain ⟨n,_,a,w,bad,bd⟩ := (width_iff hr ht hd).mp no
  let u := excess d n a
  let v := (H-r)*t
  let X (i : ℕ) : Letter := (a i+v,u i)
  have tr (i : ℕ) : Active H r t (X i) (X (i+1)) (X (i+2)) := by
    have hh := (frame_iff hr).mp (frame w bd i)
    simp only [X,Active,← hd,v,Nat.add_sub_cancel]
    exact ⟨top,Nat.lt_add_of_pos_left (w.live _),Nat.lt_add_of_pos_left (w.live _),
      Nat.lt_add_of_pos_left (w.live _),hh⟩
  let f (i : ℕ) := P (X i) (X (i+1))
  have px : Function.Periodic X n := by
    intro i;unfold X u;rw [w.pa i,w.pu i]
  have pf : Function.Periodic f n := by
    intro i;unfold f;rw [show i+n+1=i+1+n by omega,px _,px _]
  have each (i : ℕ) : f i + (↑(r*t) : ℝ) ≤ f (i+1) + (a (i+1) : ℝ) := by
    have hit := ok _ _ _ (tr i)
    change f i + (↑(H*t) : ℝ) ≤ f (i+1) + ↑(a (i+1)+v) at hit
    have e : H*t = r*t+v := by unfold v;rw [← Nat.add_mul,Nat.add_sub_of_le top]
    rw [e,Nat.cast_add,Nat.cast_add] at hit
    linarith
  have eq := sum_le_sum (s:=range n) (fun i _ => each i)
  rw [sum_add_distrib,sum_add_distrib,shift pf,sum_const,card_range,nsmul_eq_mul,
    ← Nat.cast_sum,shift w.pa,mul_comm (n : ℝ),← Nat.cast_mul] at eq
  have z : r*t*n ≤ ∑ i ∈ range n, a i := by exact_mod_cast (le_of_add_le_add_left eq)
  exact (not_lt.mpr z) bad

theorem price_iff (h : Band r t d) (top : r ≤ H) :
    Claim r d ↔ ∃ P, Good H r t P :=
  ⟨fun yes => necessary h yes H, fun ⟨P,ok⟩ => sufficient h.rank h.pos h.degree top P ok⟩

end E612.Odd.Port
