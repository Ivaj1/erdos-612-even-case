import RillLevels
namespace E612.Rill
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Ness


theorem span (s : Shift r b) (ab : A<B) (i : A*r≤4*b) (j : 4*b≤B*r)
    (h : check A B θ=true) : Nonempty (Sheet r b θ) := by
  apply sufficient (A:=A) (B:=B) (n:=B-A) (u:=B*r-4*b) (v:=4*b-A*r) _ h
  have v (t : Int) (z : B≤t) : 4*b≤t*r :=
    Int.le_trans j (Int.mul_le_mul_of_nonneg_right z (show 0≤r by have :=s.1;omega))
  have p := v (-28);have q:=v (-4);have t:=v 4
  have :=s.1
  refine ⟨⟨s.1,by omega,by omega,by omega,by grind,by grind⟩,?_,by omega,by intro;grind⟩
  unfold raster grade;split <;>split <;>first|omega|split <;>omega

theorem horizon (s : Shift r b) (i : 35*r≤b)
    (h : check 140 140 θ=true) : Nonempty (Sheet r b θ) := by
  apply sufficient (A:=140) (B:=140) (n:=1) (u:=r) (v:=0) _ h
  have :=s.1
  refine ⟨⟨s.1,by omega,by omega,by omega,by omega,by omega⟩,?_,by omega,by intro;omega⟩
  unfold raster grade;split <;>split <;>first|omega|split <;>omega

theorem allSlices (h0 : check (-56) (-28) 51=true)
    (h1 : check (-28) (-21) 51=true)
    (h2 : check (-21) (-10) 51=true)
    (h3 : check (-10) (-6) 51=true)
    (h4 : check (-6) (4) 51=true)
    (h5 : check (4) (12) 51=true)
    (h6 : check (12) (24) 37=true)
    (h7 : check (24) (32) 37=true)
    (h8 : check (32) (48) 37=true)
    (h9 : check (48) (68) 37=true)
    (h10 : check (68) (96) 37=true)
    (h11 : check (96) (140) 37=true)
    (h12 : check (140) (140) 37=true) :
    universal := by
  intro r b θ s p
  have :=s.1;have :=s.2
  rcases p with ⟨rfl,z⟩|⟨rfl,z⟩
  · by_cases a0 : 4*b≤-28*r
    · exact span s (by omega) (by omega) (by omega) h0
    by_cases a1 : 4*b≤-21*r
    · exact span s (by omega) (by omega) (by omega) h1
    by_cases a2 : 4*b≤-10*r
    · exact span s (by omega) (by omega) (by omega) h2
    by_cases a3 : 4*b≤-6*r
    · exact span s (by omega) (by omega) (by omega) h3
    by_cases a4 : 4*b≤4*r
    · exact span s (by omega) (by omega) (by omega) h4
    exact span s (by omega) (by omega) (by omega) h5
  by_cases a0 : 4*b≤24*r
  · exact span s (by omega) (by omega) (by omega) h6
  by_cases a1 : 4*b≤32*r
  · exact span s (by omega) (by omega) (by omega) h7
  by_cases a2 : 4*b≤48*r
  · exact span s (by omega) (by omega) (by omega) h8
  by_cases a3 : 4*b≤68*r
  · exact span s (by omega) (by omega) (by omega) h9
  by_cases a4 : 4*b≤96*r
  · exact span s (by omega) (by omega) (by omega) h10
  by_cases a5 : 4*b≤140*r
  · exact span s (by omega) (by omega) (by omega) h11
  exact horizon s (by omega) h12

end E612.Rill
