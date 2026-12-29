import TileCount
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}
variable {p q w k j h s v x y z P Q R S N : Int}

def label (l b e q N p w : Int) : Int :=
  if p<q then q-p-1 else if w<q then dip l e q+(q-w-1)
  else dip l e q+dip l b q+(p-q-spare l e N)

def code (r d b e q p w : Int) : Int :=
  if light r d q≤0 then 0 else label (light r d q) b e q (limit (light r d q) b e q) p w

def sizeAt (r d q : Int) := if light r d q≤0 then 1 else 2*q-1

def band (l b e q N p w : Int) :=
  (p<q ∧ q-p≤dip l e q) ∨
  (q≤p ∧ w<q ∧ q-w≤dip l b q) ∨
  (q≤p ∧ q≤w ∧ q+spare l e N≤p ∧ q+spare l b N≤w ∧
    p+w=2*q+spare l e N+spare l b N+radius l b e q N)

theorem bands (hr : 2≤r) (y : valid d b c e q)
    (h : l=light r d q) (s : 0<l) (u : tip r d b c e q p w)
    (n0 : N=limit l b e q) : band l b e q N p w := by
  obtain ⟨a,bw,j,hj⟩ := coords hr y h s u.1
  by_cases p0 : p<q
  · exact Or.inl ⟨p0,endDip a.1 hj p0⟩
  right
  by_cases w0 : w<q
  · have z : slot l e b q j w p := by
      obtain ⟨i,k,l,m,n⟩ := hj
      exact ⟨i,by omega,m,l,by rw [Int.add_comm w p];exact n⟩
    exact Or.inl ⟨by omega,w0,endDip bw.1 z w0⟩
  exact Or.inr ⟨by omega,by omega,slotTip hr y h s u n0 (by omega) (by omega)⟩

theorem labelRange (v : band l b e q N p w) (hq : 1≤q) :
    0≤label l b e q N p w ∧ label l b e q N p w<count l b e q N := by
  have d0 : 0≤dip l e q := by unfold dip;omega
  have d1 : 0≤dip l b q := by unfold dip;omega
  have d2 : 0≤radius l b e q N := by unfold radius;omega
  unfold count label
  unfold band at v
  split
  · omega
  split <;> omega

theorem index (hr : 2≤r) (y : valid d b c e q)
    (u : tip r d b c e q p w) :
    0≤code r d b e q p w ∧ code r d b e q p w<sizeAt r d q := by
  unfold code sizeAt
  split
  · omega
  rename_i l
  have q0 := y.2.2.2.1
  have z := bands hr y rfl (by omega) u rfl
  obtain ⟨_,_,j,i,k,_⟩ := coords hr y rfl (by omega) u.1
  have j0 : j≤limit (light r d q) b e q := (downIff q0).mpr k
  have x := size (show 0<limit (light r d q) b e q by omega) rfl q0
  have := labelRange z q0
  omega

theorem labelUnique {P W : Int} (v : band l b e q N p w) (z : band l b e q N P W)
    (hq : 1≤q) (a : label l b e q N p w=label l b e q N P W) :
    p=P ∨ w=W := by
  have d0 : 0≤dip l e q := by unfold dip;omega
  have d1 : 0≤dip l b q := by unfold dip;omega
  unfold label at a
  unfold band at v z
  split at a <;> split at a <;> try omega
  all_goals split at a <;> try omega
  all_goals split at a <;> omega

theorem unique {P W : Int} (hr : 2≤r) (y : valid d b c e q)
    (u : tip r d b c e q p w) (v : tip r d b c e q P W)
    (a : code r d b e q p w=code r d b e q P W) : p=P ∧ w=W := by
  unfold code at a
  split at a
  · rename_i f
    have := highTip hr y f u
    have := highTip hr y f v
    omega
  have z := labelUnique (bands hr y rfl (by omega) u rfl)
    (bands hr y rfl (by omega) v rfl) y.2.2.2.1 a
  by_cases c : P≤p ∧ W≤w
  · have := u.2 P W v.1 c.1 c.2;omega
  exact v.2 p w u.1 (by omega) (by omega)

theorem nineSize (hr : 16≤r) (hq : 1≤q) : sizeAt r (9*(3*r-1)) q≤25 := by
  unfold sizeAt light
  split
  · omega
  by_cases l : q≤13
  · omega
  have := Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤q-14 by omega)
  rw [Int.mul_sub] at this
  omega

theorem twelveSize (hq : 1≤q) : sizeAt 12 (10*(3*12-1)) q≤29 := by
  unfold sizeAt light
  split <;> omega
end E612.Fold
