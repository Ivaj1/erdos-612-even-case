import MyrtleWall
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem slide (s : Gate r L x y z R p q w) (d : m=p+q+w-24) (v : 1≤m) :
    guard r R z-guard r x L≤277200000*m ∧
    196*(guard r R z-guard r x L)≤277200000*(200*m+8-q) := by
  have f:=rawLevels s;unfold rank at f
  have l:=s.lo;have t:=s.hi;have a:=s.hp;have b:=s.hw;have hr:=s.hr
  have u : gap r R z-gap r x L=p-w := by unfold gap;omega
  by_cases k : p-w≤11*m
  · have r0 : 25200000*(p-w)≤277200000*m ∧
        196*25200000*(p-w)≤277200000*(200*m+8-q) ∧
        23100000*(p-w)≤277200000*m ∧
        196*23100000*(p-w)≤277200000*(200*m+8-q) ∧
        23100000*(p-w)+962500*(12*(q-p)+2*(p-w))≤277200000*m ∧
        196*(23100000*(p-w)+962500*(12*(q-p)+2*(p-w)))≤277200000*(200*m+8-q) ∧
        0≤200*m+8-q := by omega
    clear f
    unfold guard;omega
  have j : p=13 ∧ q=11 ∧ w=1 := by omega
  obtain ⟨rfl,rfl,rfl⟩:=j
  have a:=s.e;have b:=s.f;have g:=s.t;have e:=s.start
  have j1 : 12*L≤11*r := by omega
  have j2 : 3*gap r R z≤8*r := by unfold gap;omega
  unfold guard;omega

theorem wallStep (s : Gate r L x y z R p q w) (v : 25≤p+q+w) :
    wall r R z-wall r x L≤277200000*Harbor.cost 8 r p q w := by
  obtain ⟨j,k⟩:=slide s rfl (by omega)
  have b:=Int.mul_le_mul_of_nonneg_left j (show 0≤r-200 by have :=s.hr;omega)
  unfold wall Harbor.cost;grind

theorem earn (s : Gate r L x y z R p q w) (v : 25≤p+q+w) :
    price r R z-price r x L+max 0 (extra r R z-extra r x L)≤277200000*Harbor.cost 8 r p q w := by
  have g : Step r L x y z R p q w := ⟨s,by omega,by omega⟩
  have b:=transfer g;have k:=wallStep s v
  unfold Harbor.cost at *
  simp only [show (3:Int)*8=24 by decide] at *
  unfold extra;omega
end E612.Myrtle
