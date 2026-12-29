import SlateCheck
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

theorem road165to173 : way 165 173 (-3) := by
  apply fromTest (s:=⟨104,98,[⟨14,16,1⟩,⟨11,17,2⟩,⟨9,18,3⟩,⟨8,17,4⟩,⟨6,19,5⟩,⟨5,18,7⟩,⟨3,18,8⟩,⟨2,18,10⟩,⟨1,16,13⟩]⟩)
  decide +kernel

theorem road160to163 : way 160 163 (-1) := by
  apply fromTest (s:=⟨85,66,[⟨13,16,2⟩,⟨12,16,2⟩,⟨9,17,3⟩,⟨7,17,5⟩,⟨6,17,6⟩,⟨4,18,7⟩,⟨2,18,9⟩]⟩)
  decide +kernel

theorem road163to166 : way 163 166 (-1) := by
  apply fromTest (s:=⟨74,91,[⟨11,17,2⟩,⟨8,18,3⟩,⟨7,17,5⟩,⟨6,17,6⟩,⟨4,17,8⟩,⟨3,16,11⟩,⟨2,16,12⟩,⟨2,16,13⟩]⟩)
  decide +kernel

theorem road166to169 : way 166 169 (-1) := by
  apply fromTest (s:=⟨91,74,[⟨13,16,2⟩,⟨12,16,2⟩,⟨11,16,3⟩,⟨8,17,4⟩,⟨6,17,6⟩,⟨5,17,7⟩,⟨3,18,8⟩,⟨2,17,11⟩]⟩)
  decide +kernel

theorem road169to172 : way 169 172 (-1) := by
  apply fromTest (s:=⟨66,85,[⟨9,18,2⟩,⟨7,18,4⟩,⟨6,17,6⟩,⟨5,17,7⟩,⟨3,17,9⟩,⟨2,16,12⟩,⟨2,16,13⟩]⟩)
  decide +kernel

theorem road172to160 : way 172 160 (4) := by
  apply fromTest (s:=⟨97,97,[⟨13,16,1⟩,⟨10,18,2⟩,⟨9,17,3⟩,⟨8,17,5⟩,⟨6,18,6⟩,⟨5,17,8⟩,⟨3,17,9⟩,⟨2,18,10⟩,⟨1,16,13⟩]⟩)
  decide +kernel
end E612.Slate
