import TarnLevels
namespace E612.Tarn
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Headland


theorem span (s : Shift r b) (ab : A<B) (i : A*r≤4*b) (j : 4*b≤B*r)
    (h : check A B θ=true) : Nonempty (Sheet r b θ) := by
  apply sufficient (A:=A) (B:=B) (n:=B-A) (u:=B*r-4*b) (v:=4*b-A*r) _ h
  exact ⟨⟨s.1,by omega,by omega,by omega,by grind,by grind⟩,by intro;grind⟩

theorem horizon (s : Shift r b) (i : 35*r≤b)
    (h : check 140 140 θ=true) : Nonempty (Sheet r b θ) := by
  apply sufficient (A:=140) (B:=140) (n:=1) (u:=r) (v:=0) _ h
  have :=s.1
  exact ⟨⟨s.1,by omega,by omega,by omega,by omega,by omega⟩,by intro;omega⟩

theorem allSlices (h0 : check (-5) 4 51=true)
    (h1 : check (4) 12 51=true)
    (h2 : check (12) 24 37=true)
    (h3 : check (24) 32 37=true)
    (h4 : check (32) 48 37=true)
    (h5 : check (48) 68 37=true)
    (h6 : check (68) 96 37=true)
    (h7 : check (96) 140 37=true)
    (h8 : check (140) 140 37=true) :
    universal := by
  intro r b θ s p
  have :=s.1;have :=s.2
  rcases p with ⟨rfl,z⟩|⟨rfl,z⟩
  · by_cases a : b≤r
    · exact span s (by omega) (by omega) (by omega) h0
    exact span s (by omega) (by omega) (by omega) h1
  by_cases a0 : b≤6*r
  · exact span s (by omega) (by omega) (by omega) h2
  by_cases a1 : b≤8*r
  · exact span s (by omega) (by omega) (by omega) h3
  by_cases a2 : b≤12*r
  · exact span s (by omega) (by omega) (by omega) h4
  by_cases a3 : b≤17*r
  · exact span s (by omega) (by omega) (by omega) h5
  by_cases a4 : b≤24*r
  · exact span s (by omega) (by omega) (by omega) h6
  by_cases a5 : b≤35*r
  · exact span s (by omega) (by omega) (by omega) h7
  exact horizon s (by omega) h8

end E612.Tarn
