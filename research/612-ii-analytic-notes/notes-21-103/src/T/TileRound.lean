import TileLoad
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}
variable {p q w k j h s v x y z P Q R S N : Int}

def up (x j : Int) := (x-1)/j+1
theorem upRange (j0 : 0<j) (x : Int) :
    j*(up x j-1)<x ∧ x≤j*up x j := by
  have v := Boxes.ceil j0 x
  unfold up;grind

theorem upIff (j0 : 0<j) : up x j≤v ↔ x≤j*v := by
  obtain ⟨a,b⟩ := upRange j0 x
  constructor
  · intro h; exact Int.le_trans b (Int.mul_le_mul_of_nonneg_left h (by omega))
  intro h
  have l := Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le a h) (show 0≤j by omega)
  omega

theorem down (j0 : 0<j) (x : Int) :
    j*(x/j)≤x ∧ x<j*(x/j+1) := by
  have := Int.emod_add_ediv_mul x j
  have := Int.emod_lt_of_pos x j0
  have := Int.emod_nonneg x (show j≠0 by omega)
  grind

theorem downIff (j0 : 0<j) : v≤x/j ↔ j*v≤x := by
  obtain ⟨a,b⟩ := down j0 x
  constructor
  · intro h; exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h (by omega)) a
  intro h
  have l := Int.lt_of_mul_lt_mul_left (Int.lt_of_le_of_lt h b) (show 0≤j by omega)
  omega

def limit (l b e q : Int) := (b+e-l)/q
def spare (l x j : Int) := max 0 (up (l-x) j)
def radius (l b e q j : Int) := max 0 (up l j-q-spare l e j-spare l b j)
def dip (l x q : Int) := min (q-1) (max 0 (x-l))

def slot (l b e q j p w : Int) :=
  1≤j ∧ q*j≤b+e-l ∧ l-e≤j*(p-q) ∧ l-b≤j*(w-q) ∧ l≤j*(p+w-q)

theorem remap (h : b+c+e=d+q) (hc : 1≤c) (hq : 1≤q) :
    contact r d b c e p q w j ↔ slot (light r d q) b e q j p w := by
  unfold contact slot light
  constructor
  · rintro ⟨a,_,l,x,y,z⟩
    exact ⟨a,by grind,by grind,by grind,z⟩
  rintro ⟨a,b1,x,y,z⟩
  have v : j*q<2*r*q := by grind
  have := Int.lt_of_mul_lt_mul_right v (show 0≤q by omega)
  exact ⟨a,by omega,by grind,by grind,by grind,z⟩

theorem endDip (v : 1≤p) (h : slot l b e q j p w) (x : p<q) : q-p≤dip l e q := by
  have := Int.mul_nonneg (show 0≤j-1 by have := h.1;omega) (show 0≤q-p by omega)
  have := h.2.2.1
  have z : q-p≤e-l := by grind
  unfold dip;omega

theorem fullLimit (s : slot l b e q j p w) (hq : 1≤q) (hp : q≤p) (hw : q≤w)
    (z : limit l b e q=N) : slot l b e q N p w := by
  have v := downIff (x:=b+e-l) (v:=j) hq
  have a : j≤N := by rw [←z];exact v.mpr s.2.1
  have f := Int.mul_le_mul_of_nonneg_right a (show 0≤p-q by omega)
  have g := Int.mul_le_mul_of_nonneg_right a (show 0≤w-q by omega)
  have h := Int.mul_le_mul_of_nonneg_right a (show 0≤p+w-q by omega)
  have i := (downIff (x:=b+e-l) (v:=N) hq).mp (show N≤(b+e-l)/q by unfold limit at z;omega)
  unfold slot at *;omega

theorem box (h : 0<N) (u : q*N≤b+e-l) (hp : q≤p) (hw : q≤w) :
    slot l b e q N p w ↔
     q+spare l e N≤p ∧ q+spare l b N≤w ∧
     2*q+spare l e N+spare l b N+radius l b e q N≤p+w := by
  unfold slot radius spare
  rw [←upIff h,←upIff h,←upIff h]
  omega
end E612.Fold
