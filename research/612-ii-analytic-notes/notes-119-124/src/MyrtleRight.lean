import MyrtleLeft
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem smallChange (s : Step r L x y z R p q w) (d : m=p+q+w-24) (h : 1≤m) :
    375*(max 0 (w-q)+max 0 (p-q))≤1000*m ∧
    x+tilt r L≤R+tilt r z+16*m := by
  have u:=levels s
  unfold rank at u
  have a:=s.hp;have b:=s.hw;have l:=s.lo;have v:=s.hi
  have g : 375*(max 0 (w-q)+max 0 (p-q))≤1000*m ∧
      x+max (3*(L-z)) (2*(L-z))≤R+16*m := by omega
  refine ⟨g.1,?_⟩
  unfold tilt;omega

theorem fine (hr : 200≤r) (a b : Int) :
    F r a-F r b≤34650000*max 0 (a-b) := by
  by_cases v : a≤b
  · have :=incline hr v;omega
  have :=incline hr (show b≤a by omega);omega

theorem inc (s : Step r L x y z R p q w) (h : 25≤p+q+w) :
    inside r R z≤inside r x L+92400000*(p+q+w-24) := by
  obtain ⟨e,f⟩:=smallChange s rfl (by omega)
  have l:=s.lo;have b:=s.hi
  have :=fine s.hr R x;have :=fine s.hr L z
  have u : roof r R z≤roof r x L+92400000*(p+q+w-24) := by unfold roof;omega
  unfold inside;omega

theorem ascent (s : Step r L x y z R p q w) (h : 25≤p+q+w) (a : x≤L) (b : z≤R) :
    price r R z-price r x L≤277200000*(r*(p+q+w-24)+8-q) := by
  have u:=exposedTop s.hr b;rw [flip s.hr x L]
  have f:=exposedTop s.hr a
  have g:=smallChange s rfl (by omega)
  have t:=s.lo;have e:=s.hi;have :=fine s.hr R x;have :=fine s.hr L z
  have v:=account (v:=F r R-F r z) (u:=-(F r L-F r x)) s.hr t e (by omega)
  rw [Int.mul_neg] at v
  omega

theorem cap11 (s : Step r L x y z R p q w) (a : p=13) (b : q=11) (c : w=1) :
    edge r R z≤edge r x L+92400000 := by
  have v:=s.e;rw [a,b] at v
  have u:=s.f;rw [c,b] at u
  have l:=s.lo;have g:=s.hi;have t:=s.t;have hr:=s.hr
  have h : depth r R z≤6*r := by unfold depth;omega
  unfold edge depth;omega
end E612.Myrtle
