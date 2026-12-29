import SlateCheck
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

theorem road164to173 : way 164 173 (-3) := by
  apply fromTest (s:=⟨103,98,[⟨14,16,1⟩,⟨11,17,2⟩,⟨9,18,3⟩,⟨8,17,4⟩,⟨5,20,5⟩,⟨5,18,7⟩,⟨4,17,9⟩,⟨2,18,10⟩,⟨1,16,13⟩]⟩)
  decide +kernel

theorem road173to168 : way 173 168 (2) := by
  apply fromTest (s:=⟨98,103,[⟨13,16,1⟩,⟨10,18,2⟩,⟨9,17,4⟩,⟨7,18,5⟩,⟨5,20,5⟩,⟨4,17,8⟩,⟨3,18,9⟩,⟨2,17,11⟩,⟨1,16,14⟩]⟩)
  decide +kernel

theorem road168to171 : way 168 171 (-1) := by
  apply fromTest (s:=⟨65,72,[⟨9,18,2⟩,⟨7,18,4⟩,⟨6,17,6⟩,⟨5,17,7⟩,⟨3,17,9⟩,⟨2,17,11⟩]⟩)
  decide +kernel

theorem road161to164 : way 161 164 (-1) := by
  apply fromTest (s:=⟨72,65,[⟨11,17,2⟩,⟨9,17,3⟩,⟨7,17,5⟩,⟨6,17,6⟩,⟨4,18,7⟩,⟨2,18,9⟩]⟩)
  decide +kernel

theorem road171to160 : way 171 160 (4) := by
  apply fromTest (s:=⟨96,97,[⟨13,16,2⟩,⟨10,18,2⟩,⟨9,17,3⟩,⟨8,17,5⟩,⟨6,18,6⟩,⟨5,17,8⟩,⟨3,17,9⟩,⟨2,18,10⟩,⟨1,16,13⟩]⟩)
  decide +kernel

theorem road172to161 : way 172 161 (4) := by
  apply fromTest (s:=⟨97,96,[⟨13,16,1⟩,⟨10,18,2⟩,⟨9,17,3⟩,⟨8,17,5⟩,⟨6,18,6⟩,⟨5,17,8⟩,⟨3,17,9⟩,⟨2,18,10⟩,⟨2,16,13⟩]⟩)
  decide +kernel
end E612.Slate
