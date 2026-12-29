import CedarFlat
import FirTen
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}
variable {P : Price} {F : Cost} {D : Toll}

def charge9 (r : Int) := ∃ F D, Share r 9 F D ∧ ∀ x X i j,
  Face r 9 X x i → r<X.k → 14≤X.u → D x X i=D x X j

theorem critical (h : 16≤r) : Birch.Packing r 9 ↔ charge9 r := by
  rw [nine h]
  constructor
  · rintro ⟨F,D,l⟩
    obtain ⟨V,z,p⟩:=flatten ⟨by omega,by decide⟩ l
    exact ⟨F,V,z,fun x X i j g a q=>p x X i j ((bands9 h g a).2.2 q)⟩
  rintro ⟨F,D,k,_⟩;exact ⟨F,D,k⟩

theorem exceptional : Birch.Packing 12 10 ↔ ∃ F D, Share 12 10 F D ∧ ∀ x X i j,
    Face 12 10 X x i → 12<X.k → 16≤X.u → D x X i=D x X j := by
  rw [twelve]
  constructor
  · rintro ⟨F,D,l⟩
    obtain ⟨V,z,p⟩:=flatten ⟨by decide,by decide⟩ l
    exact ⟨F,V,z,fun x X i j g a q=>p x X i j ((bands10 g a).2.2 q)⟩
  rintro ⟨F,D,k,_⟩;exact ⟨F,D,k⟩

theorem noTen (h : 130≤r) : ¬∃ F D, Share r 10 F D := by
  rintro ⟨F,D,g⟩;exact paid ⟨by omega,by decide⟩ g (Fir.ten h)

def crossing (r t : Int) (A X Y B : Pt) := Check r t A X Y ∧ Check r t X Y B
theorem bothFail :
    crossing 3 8 ⟨29,110,1⟩ ⟨17,7,3⟩ ⟨25,7,4⟩ ⟨29,118,1⟩ ∧
    crossing 3 8 ⟨30,8,4⟩ ⟨17,8,3⟩ ⟨25,8,4⟩ ⟨30,12,3⟩ ∧
    ¬crossing 3 8 ⟨29,110,1⟩ ⟨17,7,3⟩ ⟨25,8,4⟩ ⟨30,12,3⟩ ∧
    ¬crossing 3 8 ⟨30,8,4⟩ ⟨17,8,3⟩ ⟨25,7,4⟩ ⟨29,118,1⟩ := by
  unfold crossing Check Good Large.tax
  simp only
  omega

end E612.Cedar
