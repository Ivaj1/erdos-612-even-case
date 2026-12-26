import Odd.SlabLeaders
import Odd.GullyCode

/-! Project the *tight* candidates. On the deep side of the collar both
lower inequalities are forced, even though the one in the other coordinate
is only a disjunction in the general frontier lemma. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open Fixed
set_option maxHeartbeats 4000000
variable {a b p q w x z : ℕ}
variable (f : Front a b x z q p w)
include f

theorem shallow_start (pq : p≤q) :
    (q-p)*firstD a b p q w/q+minus a b q-plus a b q ≤ z := by
  have hq := f.lo
  have c := congrArg (fun t => q*t) (sum_den f)
  simp only [Nat.mul_add] at c
  have v := Nat.mul_le_mul_left (q-p) (first_ok f)
  rw [Nat.sub_mul q p (den ..)] at v
  have h := least_bound f.pos f.pm
  rw [mul_comm _ p] at h
  have e := Nat.div_mul_le_self ((q-p)*firstD a b p q w) q
  rw [Nat.mul_comm _ q] at e
  apply Nat.le_of_mul_le_mul_left _ (show 0<q by omega)
  rw [Nat.mul_sub,Nat.mul_add]
  have g := Nat.mul_le_mul_right (den a b x z q) pq
  omega

theorem shallow_stop (ha : 193≤a) (low : q≤13) (high : floorSum q<p+w) (qp : q+1≤p) :
    z ≤ minus a b q-(plus a b q+(p-(q+1))*firstD a b p q w/q) := by
  have hq := f.lo
  have c := congrArg (fun t => q*t) (sum_den f)
  simp only [Nat.mul_add] at c
  have v := Nat.mul_le_mul_left (p-(q+1)) (first_ok f)
  rw [Nat.sub_mul p (q+1) (den ..),Nat.add_mul,one_mul] at v
  have h := exact_low f ha low high
  rw [Nat.sub_mul,one_mul] at h
  have e := Nat.div_mul_le_self ((p-(q+1))*firstD a b p q w) q
  rw [Nat.mul_comm _ q] at e
  apply Nat.le_of_mul_le_mul_left _ (show 0<q by omega)
  rw [Nat.mul_sub,Nat.mul_add]
  have g := Nat.mul_le_mul_right (den a b x z q) qp
  rw [Nat.add_mul,one_mul] at g
  omega

theorem deep_gap (hb : 193≤b) (hq : 14≤q) : (q-1)*q+minus a b q < plus a b q := by
  have hi := f.hi
  have v := Nat.mul_le_mul_right (q-14) hi
  have u := Nat.mul_le_mul_right (q-14) (show 386≤2*b by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at u v
  simp only [plus,minus,ite_eq_right (show ¬q≤13 by omega),Nat.sub_mul,one_mul]
  have g := Nat.mul_le_mul_left (2*b) hq
  omega

theorem deep_start (hb : 193≤b) (hc : collar p q) (far : q+2≤z+p) :
    p+w<q+2 ∧ (w-1)*(plus a b q-minus a b q)/(q+2-(p+w)) ≤ z := by
  obtain ⟨hq,hp⟩ := hc
  have gap := deep_gap f hb hq
  have s : floorSum q=0 := by unfold floorSum; split <;> omega
  have u := (tight f (by omega)).resolve_right (by omega)
  have d := sum_den f
  have big : q<x := by
    by_contra! h
    have o := Nat.mul_le_mul_left (q-1) h
    rw [Nat.sub_mul,one_mul] at o
    have l : den a b x z q ≤ (p-1)*den a b x z q :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hz := f.zp
  have hw := (live f).2.1
  have t := (tight f.reverse (by omega)).resolve_right (by omega)
  rw [show den a b z x q=den a b x z q by unfold den; dsimp;omega] at t
  have mc : q*(plus a b q-minus a b q) ≤ (q+2-(p+w))*den a b x z q := by
    have c := congrArg (fun n => q*n) d
    simp only [Nat.mul_add] at c
    rw [Nat.sub_mul,one_mul] at u t
    rw [Nat.mul_sub,Nat.sub_mul,Nat.add_mul,Nat.add_mul]
    omega
  have pos : p+w<q+2 := by
    by_contra! e
    rw [Nat.sub_eq_zero_of_le e,zero_mul] at mc
    exact (not_lt.mpr mc) (Nat.mul_pos (by omega) (by omega))
  refine ⟨pos,Nat.div_le_of_le_mul ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0<q by omega)
  calc
    _ = (w-1)*(q*(plus a b q-minus a b q)) := by ac_rfl
    _ ≤ (w-1)*((q+2-(p+w))*den a b x z q) := Nat.mul_le_mul_left _ mc
    _ = (q+2-(p+w))*((w-1)*den a b x z q) := by ac_rfl
    _ ≤ (q+2-(p+w))*(q*z) := Nat.mul_le_mul_left _ t
    _ = _ := by ac_rfl

theorem projected (ha : 193≤a) (ab : a≤b) :
    (collar p q ∧ p≤q ∧ z=q+1-p) ∨ (start a b p q w ≤ z ∧ z ≤ stop a b p q w) := by
  have l := lower f ha
  have u := upper f ha
  have st : z ≤ stop a b p q w := by
    unfold stop
    dsimp only
    split
    · next h => exact le_min u (shallow_stop f ha h.1 h.2.1 h.2.2)
    exact u
  by_cases c : collar p q
  · have n := narrow f (ha.trans ab) c.1
    have live₀ := live f
    by_cases e : z=q+1-p
    · exact Or.inl ⟨c,n,e⟩
    obtain ⟨s,t⟩ := deep_start f (ha.trans ab) c (by omega)
    right
    refine ⟨?_,st⟩
    simp only [start,ite_eq_left c,ite_eq_left s]
    omega
  right
  refine ⟨?_,st⟩
  simp only [start,ite_eq_right c]
  split
  · next h => exact max_le l (shallow_start f h.2.2)
  exact l
end E612.Odd.Cross.Strip.Slab.Gully
