import ChannelSlope
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

def At (x L R z : Int) (A B : Rat) : Prop :=
  ∃ j : Rat, 0≤j ∧ j≤1 ∧ A=(1-j)*x+j*R ∧ B=(1-j)*L+j*z

theorem back (v : At x L R z A B) : At z R L x B A := by
  rcases v with ⟨j,l,h,u,v⟩
  exact ⟨1-j,by grind,by grind,by grind,by grind⟩

theorem blend {a d f : Int} (v : At x L R z A B)
    (v1 : a*x+d*L≤f) (v2 : a*R+d*z≤f) :
    (a:Rat)*A+d*B≤f := by
  rcases v with ⟨j,l,h,u,v⟩
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr v1) (show 0≤1-j by grind)
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr v2) l
  subst A;subst B;grind

theorem nearSide (v : At x L R z A B) (h : 2*A<(wall t r:Rat)) :
    2*x<wall t r ∨ 2*R<wall t r := by
  by_cases u : wall t r≤2*x ∧ wall t r≤2*R
  · have := blend (a:= -2) (d:=0) (f:= -wall t r) v (by omega) (by omega)
    grind
  omega

def narrow (r : Int) (A B : Rat) :=
  7*(r:Rat)+16≤A ∧ (r:Rat)-8≤A-12*B ∧ 14*(r:Rat)+44≤A+14*B ∧ B≤(r:Rat)-1

theorem gate (s : Window 9 r L x y z R 14 13 1)
    (v : At x L R z A B) : narrow r A B := by
  have :=s.triple;have :=s.first;have :=s.last
  have :=s.left;have :=s.right;have f:=s.start;unfold Mid.mark at f
  have := blend (a:= -1) (d:=0) (f:= -(7*r+16)) v (by omega) (by omega)
  have := blend (a:= -1) (d:=12) (f:=8-r) v (by omega) (by omega)
  have := blend (a:= -1) (d:= -14) (f:= -(14*r+44)) v (by omega) (by omega)
  have := blend (a:=0) (d:=1) (f:=r-1) v (by omega) (by omega)
  unfold narrow;grind

theorem pay (s : Window t r L x y z R p q w) (v : At x L R z A B)
    (hm : 1≤p+q+w-3*t) (la : 2*A<(wall t r:Rat)) (lb : 2*B<(wall t r:Rat))
    (g : Room (span t) c b) (e : t=9 → narrow r A B → 12*c+b≤1) :
    ((q:Rat)-w)*c+((p:Rat)-q)*b≤(p:Rat)+q+w-3*t := by
  apply field s hm (nearSide v la) (nearSide (back v) lb) g
  rintro ⟨rfl,rfl,rfl,rfl⟩
  exact e rfl (gate s v)
end E612.Channel
