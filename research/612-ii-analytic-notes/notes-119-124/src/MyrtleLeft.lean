import MyrtlePrice
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem exposedTop (hr : 200≤r) (h : B≤A) :
    price r A B≤92400000*(A-B)+(3*r-1)*(F r A-F r B) := by
  have v : inside r A B≤F r A-F r B := by unfold inside;omega
  have :=Int.mul_le_mul_of_nonneg_left v (show 0≤3*r-1 by omega)
  unfold price positive;rw [ite_eq_left h];omega

theorem account (hr : 200≤r) (lo : L=z+p-q) (hi : R=x+w-q)
    (d : v≤u+92400000*(p+q+w-24)) :
    92400000*(R-z)+(3*r-1)*v-(92400000*(x-L)+(3*r-1)*u)≤
      277200000*(r*(p+q+w-24)+8-q) := by
  have :=Int.mul_le_mul_of_nonneg_left d (show 0≤3*r-1 by omega)
  grind

theorem drop (s : Step r L x y z R p q w) (d : p+q+w≤23) (f : L≤x) :
    price r R z-price r x L≤277200000*(r*(p+q+w-24)+8-q) := by
  have v : price r R z≤92400000*(R-z)+(3*r-1)*(F r R-F r z) := by
    by_cases h : z≤R
    · exact exposedTop s.hr h
    rw [flip s.hr,exposedLoss s.rev (by omega) (by omega)]
    grind
  have a:=allRate s d
  have b:=account (u:=F r x-F r L) (v:=F r R-F r z) s.hr s.lo s.hi (by omega)
  rw [exposedLoss s d f];omega

theorem still (s : Step r L x y z R p q w) (d : p+q+w=24) (f : L≤x) :
    inside r R z≤inside r x L := by
  obtain ⟨hq,hw,hp,_,zz,_⟩:=size s (by omega)
  have hr:=s.hr;have l:=s.lo;have g:=s.hi
  have a:=incline s.hr (show R≤x by omega)
  have b:=incline s.hr (show L≤z by omega)
  by_cases k : w=1
  · have l0:=narrow s (by omega) k
    have u:=s.unitR (by omega) k
    have v:=stay hr s.hl f (by omega) (by omega) (by omega)
    unfold inside;omega
  have j : x+tilt r L≤R+tilt r z := by
    by_cases e : w=2
    · rw [e] at zz;unfold tilt;omega
    unfold tilt;omega
  have u : roof r R z≤roof r x L := by unfold roof;omega
  unfold inside;omega

theorem neutral (s : Step r L x y z R p q w) (d : p+q+w=24) (f : L≤x) :
    price r R z-price r x L≤277200000*(r*(p+q+w-24)+8-q) := by
  have hr:=s.hr
  rw [exposed s (by omega) f]
  by_cases v : z≤R
  · have b:=account (u:=inside r x L) (v:=inside r R z) s.hr s.lo s.hi (by have :=still s d f;omega)
    unfold price positive;rw [ite_eq_left v];omega
  rw [flip hr,exposed s.rev (by omega) (by omega)]
  have h1:=(nonneg hr f).1;have h2:=(nonneg hr (show R≤z by omega)).1
  have b:=account (u:=inside r x L) (v:=-inside r z R) s.hr s.lo s.hi (by omega)
  rw [Int.mul_neg] at b
  omega
end E612.Myrtle
