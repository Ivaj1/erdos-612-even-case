import Rays
/-!
Reduction to a price on all marked cuts. The geometric construction
and subdivision of its chords are independent of this interface.
-/
namespace E612.Planar
open Seams Ledger Cycle
set_option maxHeartbeats 4000000
variable {r L x y z R p q w : Int} {a u : Seq} {n : Nat}

def guardRoom (r A B : Int) :=
  max 0 (min (2*(14*(r-2)-A-B))
    (min (27*(r-2)-2*A-B) (27*(r-2)-A-2*B)))

theorem size (r A B : Int) (h : 0≤r) :
    r*guardRoom r A B≤Mixed.reserve r A B ∧ r*guardRoom r A B≤Mixed.reserve r B A := by
  have i : guardRoom r A B≤max 0 (room2 r A B-30) := by
    unfold guardRoom room2; omega
  have j := Int.mul_le_mul_of_nonneg_left i h
  rw [show room2 r A B = room2 r B A by unfold room2; omega] at i
  have k := Int.mul_le_mul_of_nonneg_left i h
  unfold Mixed.reserve; omega

structure Field (r : Int) (V : Charges.Price) : Prop where
  bound : ∀ A B, 1≤A → 1≤B → lit r A B →
    -(guardRoom r A B:Rat)≤12*V A B ∧ 12*V A B≤(guardRoom r A B:Rat)
  segment : ∀ L x y z R p q w, Step r L x y z R p q w →
    (r:Rat)*(V R z-V x L)≤(cost r p q w:Rat)

def fee (r : Int) (V : Charges.Price) : Charges.Price :=
  fun A B => -12*(r:Rat)*V A B

theorem whole (s : Word r a u) {V : Charges.Price} (f : Field r V)
    (d : Period n a) (c : Period n u) : (n:Rat)*9*r≤sum n (widths a) := by
  apply from_price (φ:=fee r V) s _ d c
  constructor
  · intro A B ha hb h
    obtain ⟨b1,b2⟩ := f.bound A B ha hb h
    have hr : 0≤r := by have := s.hr; omega
    have i := Rat.intCast_le_intCast.mpr (size r A B hr).1
    have j := Rat.intCast_le_intCast.mpr (size r A B hr).2
    have hr' : (0:Rat)≤r := by have := Rat.intCast_le_intCast.mpr hr; grind
    have := Rat.mul_le_mul_of_nonneg_left b1 hr'
    have := Rat.mul_le_mul_of_nonneg_left b2 hr'
    unfold fee
    grind
  · intro k l h
    have i := pair s k
    have j := pair s (k+1)
    have t := s.triple k
    have b := s.triple (k+1)
    have e := s.triple (k+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at b e j
    have u1 := f.segment (a k) (a (k+1)) (a (k+2)) (a (k+3)) (a (k+4))
      (u (k+1)) (u (k+2)) (u (k+3))
      ⟨s.hr,s.ha k,s.ha _,s.ha _,s.ha _,s.ha _,s.hu k,s.hu (k+1),s.hu (k+2),b,
        by omega,by omega,i,by grind,l,h⟩
    unfold fee
    grind

-- A list of subsegments with nonnegative lengths adding up to one.
-- Each increment is bounded by the length times the same signed fee.
inductive Chain (cost : Rat) : Rat → Rat → Rat → Prop where
  | nil (x : Rat) : Chain cost x x 0
  | cons {a b c l t : Rat} (h : b-a≤l*cost)
      (rest : Chain cost b c t) : Chain cost a c (l+t)
theorem addChain {cost a b t : Rat} (u : Chain cost a b t) : b-a≤t*cost := by
  induction u with
  | nil => grind
  | cons h r ih => grind

theorem rate {r H m q : Int} {s : Rat} (hh : 1≤H) (hr : H≤r)
    (v : (H:Rat)*s≤(H:Rat)*m-(max 0 (q-9):Int)) :
    (r:Rat)*s≤(r:Rat)*m+9-q := by
  have l := Rat.intCast_le_intCast.mpr hr
  have j := Rat.intCast_le_intCast.mpr hh
  have i := Rat.intCast_le_intCast.mpr (show 0≤max 0 (q-9) by omega)
  have k := Rat.intCast_le_intCast.mpr (show q-9≤max 0 (q-9) by omega)
  have h : 0<(H:Rat) := by grind
  have t : s≤(m:Rat) := Rat.le_of_mul_le_mul_left (by grind) h
  have := Rat.mul_nonneg (show 0≤(r:Rat)-H by grind) (show 0≤(m:Rat)-s by grind)
  grind
end E612.Planar
