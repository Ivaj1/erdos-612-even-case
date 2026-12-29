import RillSides
namespace E612.Rill
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Ness


def b1 (A B : Int) : Edge := ⟨-92,-5905000+27500*A,-5905000+27500*B⟩
def b2 (A B : Int) : Edge := ⟨-339,-26225000+137500*A,-26225000+137500*B⟩
def b3 (A B : Int) : Edge := ⟨-37,-3265000+27500*A,-3265000+27500*B⟩
def tilt (A B : Int) : Slice :=
  if A=B then beginSlice else
    ((beginSlice.add (b1 A B)).add (b2 A B)).add (b3 A B)

theorem basic (m : Mix r b A B u v n) (i : 0≤j) (f : j<8500*r) :
    beginSlice.ok u v n j := by
  have :=Int.mul_nonneg (show 0≤n by have :=m.den;omega) i
  have :=Int.mul_le_mul_of_nonneg_left (show j≤8500*r by omega) (show 0≤n by have :=m.den;omega)
  have :=m.eq
  simp only [beginSlice,Slice.ok,Box.covers,Box.left,Box.right]
  grind

theorem tiltOk (m : Gap r b A B u v n) (i : 0≤j) (f : j<8500*r) (d : bend r b j) :
    (tilt A B).ok u v n j := by
  have h:=basic m.toMix i f
  unfold tilt;split
  · exact h
  next v0 =>
    have :=m.eqB v0
    have :=m.eq
    have z : 0≤n :=by have :=m.den;omega
    have :=Int.mul_le_mul_of_nonneg_left d.1 z
    have :=Int.mul_le_mul_of_nonneg_left d.2.1 z
    have :=Int.mul_le_mul_of_nonneg_left d.2.2 z
    exact addOk m.toMix (addOk m.toMix (addOk m.toMix h (by simp only [Edge.valid,b1];grind))
      (by simp only [Edge.valid,b2];grind)) (by simp only [Edge.valid,b3];grind)

def far (B : Int) : Claim := ⟨⟨52510,85000,52510,85000⟩,0,if 4<B then -1000 else -4000⟩
def corner (A B : Int) : List Claim :=
  let t:=tilt A B
  if t.low≤t.high then [far B,⟨t.span,0,0⟩] else [far B]

theorem farOk (m : Gap r b A B u v n) (i : 0≤j) (f : j<8500*r) (g : r<b) (a : 5251*r≤j) :
    ∃ t∈corner A B, t.src.covers u v n j ∧ -1000≤t.lead := by
  refine ⟨far B,by simp only [corner];split <;>simp,?_,by simp [far,m.after g]⟩
  have :=Int.mul_le_mul_of_nonneg_left a (show 0≤n by have :=m.den;omega)
  have :=Int.mul_le_mul_of_nonneg_left (show j≤8500*r by omega) (show 0≤n by have :=m.den;omega)
  have :=m.eq
  simp only [far,Box.covers,Box.left,Box.right]
  grind

theorem cornerOk (m : Gap r b A B u v n) (i : 0≤j) (f : j<8500*r) (d : bend r b j) :
    ∃ t∈corner A B, t.src.covers u v n j ∧ 0≤t.lead := by
  have h:=tiltOk m i f d
  simp only [corner,ite_eq_left (feasible m.toMix h)]
  exact ⟨⟨_,0,0⟩,List.mem_cons_of_mem _ (List.mem_cons_self ..),h.1,Int.le_refl _⟩

end E612.Rill
