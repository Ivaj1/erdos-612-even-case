import TileFinal
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}
variable {p q w k j h s v x y z P Q R S N : Int}

def lastJ (l b e q p : Int) := min (limit l b e q) ((e-l)/(q-p))
def value (l b q p j : Int) := max 1 (q+max (up (l-b) j) (up l j-p))
def options (l b e q p j : Int) :=
  j=lastJ l b e q p ∨ j=b/p ∨ j=up b p

theorem firstSide (hp : p<q) (hq : 1≤q) :
    j≤lastJ l b e q p ↔ q*j≤b+e-l ∧ l-e≤j*(p-q) := by
  unfold lastJ
  have a : j≤(e-l)/(q-p) ↔ l-e≤j*(p-q) := by
    rw [downIff (show 0<q-p by omega)]
    constructor <;> intro h <;> grind
  have f : j≤limit l b e q ↔ q*j≤b+e-l := downIff hq
  omega

theorem chosen (s : 0<l) (h : slot l b e q j p w)
    (hq : 1≤q) (hp : 1≤p) (pq : p<q) :
    ∃ k, slot l b e q k p w ∧ options l b e q p k := by
  let M:=lastJ l b e q p
  obtain ⟨a,y,u,v,x⟩ := h
  have q0 : 0≤p+w-q := by
    have := Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le (show j*0<l by omega) x)
      (show 0≤j by omega)
    omega
  have m : j≤M := (firstSide pq hq).mpr ⟨y,u⟩
  have g (k : Int) (lo : 1≤k) (hi : k≤M)
      (m1 : l-b≤k*(w-q)) (m2 : l≤k*(p+w-q)) : slot l b e q k p w := by
    have z := (firstSide pq hq).mp hi
    exact ⟨lo,z.1,z.2,m1,m2⟩
  by_cases z : q≤w
  · have a1 := Int.mul_le_mul_of_nonneg_right m (show 0≤w-q by omega)
    have a2 := Int.mul_le_mul_of_nonneg_right m q0
    exact ⟨M,g M (by omega) (Int.le_refl _) (by omega) (by omega),Or.inl rfl⟩
  by_cases f : p*j≤b
  · let k:=min M (b/p)
    have j0 : j≤b/p := (downIff hp).mpr f
    have n : j≤k := by unfold k;omega
    have nb : p*k≤b := (downIff hp).mp (by unfold k;omega)
    have u := Int.mul_le_mul_of_nonneg_right n q0
    have y : l-b≤k*(w-q) := by grind
    refine ⟨k,g k (by omega) (by unfold k;omega) y (by omega),?_⟩
    unfold options k M;omega
  have v1 : up b p≤j := (upIff hp).mpr (by omega)
  have l1 := (upRange hp b).2
  by_cases a0 : b≤0
  · have i : 1≤M := by omega
    have b0 : l-b≤M*(w-q) := by
      have := Int.mul_nonneg (show 0≤j by omega) (show 0≤q-w by omega)
      grind
    have z := Int.mul_le_mul_of_nonneg_right m q0
    exact ⟨M,g M i (Int.le_refl _) b0 (by omega),Or.inl rfl⟩
  have a1 : 1≤up b p := by
    by_cases w : up b p≤0
    · have := (upIff hp).mp w;omega
    omega
  have v2 := Int.mul_nonneg (show 0≤j-up b p by omega) (show 0≤q-w by omega)
  have k0 : l-b≤up b p*(w-q) := by grind
  have k1 : l≤up b p*(p+w-q) := by grind
  exact ⟨_,g (up b p) a1 (by omega) k0 k1,Or.inr (Or.inr rfl)⟩

theorem valIff (a : 1≤j) : value l b q p j≤w ↔
    1≤w ∧ l-b≤j*(w-q) ∧ l≤j*(p+w-q) := by
  rw [←upIff a,←upIff a]
  unfold value;omega

theorem sideWidth (a : 1≤j) (s : 0<l) (b0 : 1≤b) (x : l-b≤j*(w-q)) :
    1≤b+w-q := by
  by_cases m : w-q≤0
  · have := Int.mul_nonneg (show 0≤j-1 by omega) (show 0≤q-w by omega)
    grind
  omega

theorem wings (hr : 2≤r) (y : valid d b c e q)
    (h : l=light r d q) (s : 0<l) (u : tip r d b c e q p w) (pq : p<q) :
    ∃ j, 1≤j ∧ j≤lastJ l b e q p ∧ options l b e q p j ∧ w=value l b q p j := by
  obtain ⟨v,x,j,f⟩ := coords hr y h s u.1
  have q0 := y.2.2.2.1
  obtain ⟨k,⟨a,g,b0,c0,z⟩,i⟩ := chosen s f q0 v.1 pq
  have l1 := (firstSide pq q0).mpr ⟨g,b0⟩
  refine ⟨k,a,l1,i,?_⟩
  have l2 := (valIff a).mpr ⟨x.1,c0,z⟩
  let M:=value l b q p k
  have m : M≤w := l2
  obtain ⟨h0,h1,h2⟩ := (valIff (l:=l) (b:=b) (p:=p) (q:=q) a).mp (Int.le_refl M)
  have left := sideWidth a s y.1.1 h1
  have right := x.2.2
  have S : slot l b e q k p M := ⟨a,g,b0,h1,h2⟩
  have C : contact r d b c e p q M k := (remap y.2.2.2.2 y.2.1.1 q0).mpr (h ▸ S)
  have f := u.2 p M ((side hr y).mpr
    ⟨v,⟨h0,left,by omega⟩,Or.inr ⟨k,C⟩⟩) (Int.le_refl _) m
  exact f.2.symm
end E612.Fold
