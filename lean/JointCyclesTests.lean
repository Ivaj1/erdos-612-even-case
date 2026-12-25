import Odd.JointCycles

namespace E612.Odd.Joint.Limits

#print seen
#print side
#print localTest
#check @local_of_verified
#check @flexible9
#check @flexible8

example : localTest 9 33425 100354 12633107 T9.vals := at9
example : localTest 8 3745 11329 948168 T8.vals := at8
example : ¬localTest 9 33425 100354 12560691 T9.vals :=
  fun h => by have := exclude9 h; omega
example : ¬localTest 8 3745 11329 939372 T8.vals :=
  fun h => by have := exclude8 h; omega
example : ¬localTest 8 3745 11317 939161 T8.vals :=
  fun h => by have := exclude8 h; omega

#print axioms seen_le
#print axioms weaken
#print axioms local_of_verified
#print axioms at9
#print axioms at8
#print axioms slopes9
#print axioms slopes8
#print axioms exclude9
#print axioms exclude8
#print axioms flexible9
#print axioms flexible8
#print axioms forcing9
#print axioms forcing8
#print axioms stable9
#print axioms stable8
#print axioms width9
#print axioms width8

end E612.Odd.Joint.Limits
