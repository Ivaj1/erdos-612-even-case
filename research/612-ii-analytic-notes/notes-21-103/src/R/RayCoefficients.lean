import RayRows
namespace E612.Rays
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
def series12 : List Block := [⟨⟨15,6⟩,⟨19,6⟩,⟨1,1⟩,0⟩,
  ⟨⟨11,4⟩,⟨20,7⟩,⟨2,1⟩,1⟩,
  ⟨⟨8,3⟩,⟨21,7⟩,⟨3,1⟩,2⟩,
  ⟨⟨7,3⟩,⟨21,7⟩,⟨4,1⟩,3⟩,
  ⟨⟨6,2⟩,⟨21,7⟩,⟨5,2⟩,4⟩]
def fees12 := duties ⟨12,4⟩ ⟨18,6⟩ (series12.map make)
theorem check12 : fees12.all (good [94,148,196,219,253] 50 ⟨6,2⟩ ⟨22,8⟩)=true := by
  decide +kernel

def series13 : List Block := [⟨⟨16,9⟩,⟨21,9⟩,⟨1,1⟩,1⟩,
  ⟨⟨17,9⟩,⟨20,9⟩,⟨2,1⟩,2⟩,
  ⟨⟨12,8⟩,⟨22,10⟩,⟨2,1⟩,3⟩,
  ⟨⟨13,7⟩,⟨21,10⟩,⟨3,1⟩,4⟩,
  ⟨⟨11,5⟩,⟨22,10⟩,⟨3,1⟩,5⟩,
  ⟨⟨10,5⟩,⟨22,10⟩,⟨4,2⟩,6⟩,
  ⟨⟨9,4⟩,⟨22,10⟩,⟨5,2⟩,7⟩,
  ⟨⟨6,3⟩,⟨25,11⟩,⟨4,2⟩,8⟩,
  ⟨⟨6,3⟩,⟨24,10⟩,⟨5,3⟩,9⟩,
  ⟨⟨6,4⟩,⟨23,10⟩,⟨6,3⟩,10⟩]
def fees13 := duties ⟨13,6⟩ ⟨20,9⟩ (lead ⟨20,9⟩::series13.map make)
theorem check13 : fees13.all (good [420,452,555,580,612,635,674,716,725,743,755] 33 ⟨1,0⟩ ⟨19,9⟩)=true := by
  decide +kernel

def series14 : List Block := [⟨⟨17,6⟩,⟨22,6⟩,⟨1,1⟩,0⟩,
  ⟨⟨13,4⟩,⟨23,7⟩,⟨2,1⟩,1⟩,
  ⟨⟨9,3⟩,⟨25,7⟩,⟨3,1⟩,2⟩,
  ⟨⟨8,2⟩,⟨25,7⟩,⟨5,1⟩,3⟩,
  ⟨⟨7,2⟩,⟨25,7⟩,⟨6,2⟩,4⟩]
def fees14 := duties ⟨14,4⟩ ⟨21,6⟩ (series14.map make)
theorem check14 : fees14.all (good [60,105,151,175,204] 50 ⟨7,2⟩ ⟨26,8⟩)=true := by
  decide +kernel

def series15 : List Block := [⟨⟨18,6⟩,⟨24,11⟩,⟨2,1⟩,1⟩,
  ⟨⟨13,7⟩,⟨26,11⟩,⟨3,1⟩,2⟩,
  ⟨⟨12,5⟩,⟨26,11⟩,⟨4,2⟩,3⟩,
  ⟨⟨11,4⟩,⟨26,11⟩,⟨5,2⟩,4⟩,
  ⟨⟨8,4⟩,⟨28,11⟩,⟨5,2⟩,5⟩,
  ⟨⟨9,3⟩,⟨25,11⟩,⟨8,3⟩,6⟩]
def fees15 := duties ⟨15,6⟩ ⟨23,9⟩ (lead ⟨23,9⟩::series15.map make)
theorem check15 : fees15.all (good [469,555,606,622,671,706,745] 33 ⟨1,0⟩ ⟨22,9⟩)=true := by
  decide +kernel

def series17 : List Block := [⟨⟨21,9⟩,⟨27,9⟩,⟨2,1⟩,1⟩,
  ⟨⟨19,5⟩,⟨27,11⟩,⟨3,1⟩,2⟩,
  ⟨⟨14,5⟩,⟨29,11⟩,⟨4,1⟩,3⟩,
  ⟨⟨13,4⟩,⟨28,11⟩,⟨6,2⟩,4⟩,
  ⟨⟨10,3⟩,⟨30,11⟩,⟨7,3⟩,5⟩]
def fees17 := duties ⟨17,6⟩ ⟨26,9⟩ (lead ⟨26,9⟩::series17.map make)
theorem check17 : fees17.all (good [428,503,554,606,650,706] 33 ⟨1,0⟩ ⟨25,9⟩)=true := by
  decide +kernel

end E612.Rays
