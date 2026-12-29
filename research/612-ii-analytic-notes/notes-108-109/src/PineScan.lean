import PineFilter
namespace E612.Pine
open Large Quoin Cedar Juniper
open HalfCore (total)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt} {W : Cost} {M : Mark}

variable {D : Box} {xs : List Pt}
theorem scanPay (H : Range r t) (T : Rule r t h W D) (z : 0≤h)
    (l : Best r D M) (a : Good r t A) (b : Good r t B)
    (w : Scan r t A X xs Z U) (e : Check r t Z U B) :
    ∃ Y, Check r t A X Y ∧ Good r t Y ∧
      price r t W M A X Y-price r t W M Z U B≤fee r t xs := by
  induction xs generalizing A X with
  | nil =>
    simp only [Scan] at w
    obtain ⟨rfl,rfl⟩:=w
    exact ⟨B,e,b,by simp [fee]⟩
  | cons X' xs ih =>
    rw [Scan] at w
    obtain ⟨rfl,Y,d,f⟩:=w
    obtain ⟨V,c,v,s⟩:=ih d.1 f
    have :=transfer H T z l a v d c
    refine ⟨Y,d,c.1,?_⟩
    unfold fee at *
    simp only [List.map_cons,List.sum_cons,List.length_cons, Int.natCast_succ,Int.mul_add, Int.mul_one]
    omega

theorem entry (H : Range r t) (T : Rule r t h W D) (z : 0≤h)
    (l : Best r D M) (a : Good r t A) (b : Good r t B)
    (w : Scan r t A X xs Z U) (e : Check r t Z U B) (p : X.k≤r) (q : U.k≤r) :
    W A.a X.a+M A X-(W Z.a U.a+M Z U)≤fee r t xs := by
  obtain ⟨Y,d,g,k⟩:=scanPay H T z l a b w e
  simpa only [price,ite_eq_right (Int.not_lt_of_ge p),ite_eq_right (Int.not_lt_of_ge q)] using k
end E612.Pine
