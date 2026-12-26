import Odd.PortCode

/-! Local validity on the two sides of a cut. Each side needs just its
own cap. Compatibility of the two tests bounds the true colour demand. -/
namespace E612.Odd.Port
open Mark (count due)
set_option maxHeartbeats 1400000
variable {r t d x y z p w : ℕ} {i j : Code t}

theorem neutral (r x y t : ℕ) :
    ∃ i : Code t, read r x y i = (0,0) ∧ read r y x i.rev = (0,0) := by
  by_cases h : start r x + start r y ≤ slots t
  · refine ⟨⟨3*start r x,by omega⟩,?_,?_⟩
    · simp [read]
    unfold read
    apply ite_eq_right
    rw [Fin.val_rev]
    dsimp only
    omega
  exact ⟨0,by simp [read,h],by simp [read,show ¬start r y+start r x ≤ slots t by omega]⟩

abbrev Msg := ℕ × ℕ
def OK (r x p y : ℕ) (a b : Msg) :=
  (if a.1=0 then x≤r*p else a.1=p ∧ r*p<x) ∧
  (b.1 ≠ 0 → b.2 = due r y b.1 x p)
def price (r x p y : ℕ) (a b : Msg) :=
  if b.1=0 then a.2 else due r x p y b.1
def pass (r x p y : ℕ) (i : Code t) :=
  OK r x p y (read r x y i) (read r y x i.rev)
def pay (r x p y : ℕ) (i : Code t) :=
  price r x p y (read r x y i) (read r y x i.rev)

theorem clear (hp : 0 < p) (low : x≤r*p) (low' : y≤r*w) : due r x p y w = 0 := by
  have := Mark.le_half hp low
  have h := Nat.mul_le_mul_right w (show r ≤ 2*r-count x p by omega)
  unfold due
  omega

theorem compatible (hp : 0 < p) (a : pass r x p y i) (b : pass r y w x i.rev) :
    due r x p y w ≤ pay r x p y i := by
  unfold pass at a b
  rw [Fin.rev_rev] at b
  unfold pay
  suffices ∀ c e, OK r x p y c e → OK r y w x e c → due r x p y w ≤ price r x p y c e from
    this _ _ a b
  rintro c e ⟨l,_⟩ ⟨q,v⟩
  unfold price
  split
  next h =>
    rw [ite_eq_left h] at q
    split at l
    · rw [clear hp l q]; omega
    next hc => rw [v hc,l.1]
  next h =>
    rw [ite_eq_right h] at q
    rw [q.1]

def Seam (r x p y w : ℕ) (i : Code t) :=
  pass r x p y i ∧ pass r y w x i.rev ∧
    pay r x p y i = due r x p y w ∧ pay r y w x i.rev = due r y w x p

theorem Seam.flip (h : Seam r x p y w i) : Seam r y w x p i.rev := by
  unfold Seam
  rw [Fin.rev_rev]
  exact ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem marked (b : Band r t d) (hx : 1 ≤ x) (hy : 1 ≤ y) (hp : 1 ≤ p)
    (big : r*p < x) (low : y ≤ r*w) (bd : x+y ≤ d+p) (size : x ≤ 2*r*p)
    (pay' : due r x p y w < p) : ∃ i : Code t, Seam r x p y w i := by
  obtain ⟨i,l,q⟩ := pack b hx hy hp big bd size pay'
  exact ⟨i,by simp [Seam,pass,pay,l,q,OK,price,show p ≠ 0 by omega,big,low]⟩

theorem seam (b : Band r t d) (hx : 1 ≤ x) (hy : 1 ≤ y) (hp : 1 ≤ p) (hw : 1 ≤ w)
    (pair : x*w+y*p ≤ 2*r*p*w) (bd : x+y ≤ d+p) (bd' : x+y ≤ d+w)
    (size : x ≤ 2*r*p) (size' : y ≤ 2*r*w)
    (lhs : due r x p y w < p) (rhs : due r y w x p < w) :
    ∃ i : Code t, Seam r x p y w i := by
  by_cases high : r*p < x
  · have low : y ≤ r*w := by
      by_contra! no
      linarith only [pair,Nat.mul_lt_mul_of_pos_right high hw,Nat.mul_le_mul_right p no.le]
    exact marked b hx hy hp high low bd size lhs
  by_cases high' : r*w < y
  · obtain ⟨i,e⟩ := marked b hy hx hw high' (by omega) (by omega) size' rhs
    exact ⟨i.rev,e.flip⟩
  obtain ⟨i,l,q⟩ := neutral r x y t
  have u := not_lt.mp high
  have v := not_lt.mp high'
  exact ⟨i,by simp [Seam,pass,pay,l,q,OK,price,u,v,clear hp u v,clear hw v u]⟩

def test (r x y z p : ℕ) (i j : Code t) :=
  0<p ∧ count y p ≤ 2*r ∧ pass r y p x i ∧ pass r y p z j ∧
    y+pay r y p x i+pay r y p z j ≤ count y p*p

theorem swap (h : test r x y z p i j) : test r z y x p j i :=
  ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.1,by rw [Nat.add_right_comm];exact h.2.2.2.2⟩

instance : Decidable (test r x y z p i j) := by unfold test pass OK;infer_instance
end E612.Odd.Port
