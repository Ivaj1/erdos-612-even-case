import SlateCheck
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

theorem road164to170 : way 164 170 (-2) := by
  apply fromTest (s:=⟨89,73,[⟨13,16,2⟩,⟨12,16,2⟩,⟨11,16,3⟩,⟨8,17,4⟩,⟨6,17,6⟩,⟨5,17,7⟩,⟨3,17,9⟩,⟨2,17,11⟩]⟩)
  decide +kernel

theorem road170to164 : way 170 164 (2) := by
  apply fromTest (s:=⟨109,107,[⟨13,17,1⟩,⟨11,17,2⟩,⟨10,17,3⟩,⟨9,17,4⟩,⟨7,17,5⟩,⟨5,18,6⟩,⟨4,18,8⟩,⟨3,17,10⟩,⟨2,17,11⟩,⟨1,17,13⟩]⟩)
  decide +kernel

theorem road162to168 : way 162 168 (-2) := by
  apply fromTest (s:=⟨73,89,[⟨11,17,2⟩,⟨9,17,3⟩,⟨7,17,5⟩,⟨6,17,6⟩,⟨4,17,8⟩,⟨3,16,11⟩,⟨2,16,12⟩,⟨2,16,13⟩]⟩)
  decide +kernel

theorem road168to162 : way 168 162 (2) := by
  apply fromTest (s:=⟨107,109,[⟨13,17,1⟩,⟨11,17,2⟩,⟨10,17,3⟩,⟨8,18,4⟩,⟨6,18,5⟩,⟨5,17,7⟩,⟨4,17,9⟩,⟨3,17,10⟩,⟨2,17,11⟩,⟨1,17,13⟩]⟩)
  decide +kernel

theorem road173to167 : way 173 167 (2) := by
  apply fromTest (s:=⟨98,104,[⟨13,16,1⟩,⟨10,18,2⟩,⟨8,18,3⟩,⟨7,18,5⟩,⟨5,19,6⟩,⟨4,17,8⟩,⟨3,18,9⟩,⟨2,17,11⟩,⟨1,16,14⟩]⟩)
  decide +kernel

theorem road167to165 : way 167 165 (1) := by
  apply fromTest (s:=⟨64,64,[⟨9,18,2⟩,⟨8,17,4⟩,⟨4,21,4⟩,⟨4,17,8⟩,⟨2,18,9⟩]⟩)
  decide +kernel
end E612.Slate
