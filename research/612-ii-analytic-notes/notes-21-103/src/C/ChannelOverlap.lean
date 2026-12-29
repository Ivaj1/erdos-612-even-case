import ChannelLow
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}


def Loss (t r : Int) (A B : Rat) : Prop :=
  ∃ L x y z R p q w : Int, Window t r L x y z R p q w ∧ At x L R z A B ∧ p+q+w<3*t

theorem roomAt (v : Loss t r A B) : 2*A<(wall t r:Rat) ∧ 2*B<(wall t r:Rat) := by
  obtain ⟨L,x,y,z,R,p,q,w,s,pt,h⟩ := v
  have := (widths s h).1;have := (widths (flip s) (by omega)).1;have := cap s h
  have := blend (a:=2) (d:=0) (f:=wall t r-1) pt (by omega) (by omega)
  have := blend (a:=0) (d:=2) (f:=wall t r-1) pt (by omega) (by omega)
  grind

theorem touch (s : Window 9 r L x y z R p q w) (h : p+q+w<27)
    (pt : At x L R z A B) (n : narrow r A B) :
    p=9 ∧ q=16 ∧ w=1 ∧ 188≤r ∧ (r=188 → A=1332 ∧ B=96) := by
  have v := cap s (by omega)
  unfold narrow at n
  rcases shapes s h with small|⟨rfl,rfl,rfl,b⟩|⟨rfl,rfl,rfl,b⟩
  · have := blend (a:=1) (d:=0) (f:=7*r) pt (by omega) (by omega);grind
  · have := blend (a:=1) (d:= -2) (f:=6*r-2) pt (by omega) (by omega);grind
  have := blend (a:=7) (d:= -9) (f:=45*r) pt (by omega) (by omega)
  have lo : 188≤(r:Rat) := by grind
  refine ⟨rfl,rfl,rfl,Rat.intCast_le_intCast.mp (by grind),?_⟩
  intro e
  have := congrArg (fun u : Int => (u:Rat)) e
  constructor <;> apply Rat.le_antisymm <;> grind

theorem localRate (s : Window t r L x y z R p q w) (v : At x L R z A B)
    (hm : 1≤p+q+w-3*t) (u : Loss t r A B)
    (g : Room (span t) c b)
    (e : t=9 → 188≤r → narrow r A B → 12*c+b≤1) :
    ((q:Rat)-w)*c+((p:Rat)-q)*b≤(p:Rat)+q+w-3*t := by
  apply pay s v hm (roomAt u).1 (roomAt u).2 g
  rintro rfl hn
  obtain ⟨L',x',y',z',R',p',q',w',s',pt',h'⟩ := u
  exact e rfl (touch s' (by omega) pt' hn).2.2.2.1 hn
end E612.Channel
