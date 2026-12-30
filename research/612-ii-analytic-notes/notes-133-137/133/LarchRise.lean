import LarchFees
namespace E612.Larch
set_option maxHeartbeats 21000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}


theorem rareStep (a : Gate r L x y z R p q w) (t : rare p q w) :
    26*24*(cap r x L-cap r R z) +16*(pocket r x L-pocket r R z)
       +26*67*(max 0 (L-r)-max 0 (z-r)) ≤ money p q w := by
  obtain ⟨i,j,k⟩:=faces a
  have :=a.hr;have :=a.lo;have :=a.hi
  have :=a.e;have :=a.t;have :=a.start.1
  have h : 14*r+13≤R+14*z ∨ (pocket r x L=0 ∧ L≤r) := by
    by_cases c : 14*r+13≤R+14*z
    · exact Or.inl c
    have : 117*r≤26*(x-12*L) ∧ L≤r := by
      rcases t with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
    right;unfold pocket angle;omega
  rcases h with f|⟨b,c⟩
  · have : cap r x L≤cap r R z := by unfold cap;omega
    have i0 : 16*slide p q w +26*67*max 0 (p-q) ≤ money p q w := by
      rcases t with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold slide money <;> omega
    omega
  have e2 : cap r x L≤cap r R z ∨ R+14*z<14*r+13 := by unfold cap;omega
  rcases e2 with hh|h1
  · have h0 : 0≤pocket r R z := by unfold pocket;omega
    have : 0≤money p q w := by rcases t with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold money <;> omega
    omega
  have i1 : 26*24*slip p q w ≤ money p q w := by
    rcases t with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold slip money <;> omega
  have h0 : 0≤pocket r R z := by unfold pocket;omega
  omega

theorem rise (a : Gate r L x y z R p q w) (m : 28≤p+q+w) :
    core r x L ≤ core r R z+26*1675*(p+q+w-27) := by
  by_cases b : p+q+w=28
  · have h:=firstStep a b;unfold core; omega
  have e : 26*24*(cap r x L-cap r R z) +16*(pocket r x L-pocket r R z)
       +26*67*(max 0 (L-r)-max 0 (z-r)) ≤ money p q w := by
    rcases costs a.hp a.hw a.levels (by omega) with c|d
    · have f:=faces a;unfold rough at c;omega
    · exact rareStep a d
  have :=a.lo;have :=a.hi;unfold money at e;unfold core linear;omega

end E612.Larch
