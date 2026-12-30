import AlderWall
namespace E612.Alder
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}

def Safe (r A B Q : Int) :=
  Q≤402000000*r-3000*axis r A B ∨
  (width A B≤56000*r ∧
    (Q≤402000000*r-3000*axis r A B+1000*(56000*r-width A B) ∨
      (110000*r≤alt r A B ∧ Q≤547800000*r-3000*alt r A B)))

theorem rebate (hr : 250≤r) (a : 0<B) (b : B≤A)
    (z : A≤10*r ∧ A+B≤11*r ∧ (A≤7*r ∨ 3*A≤20*r+10*B ∨ 5*A≤36*r+9*B))
    (u : Safe r A B C) :
    33*C≤37500000*shell r A B ∧
    495000*width A B + 8239*C≤9225000000*shell r A B := by
  have f := exactAlt r A B
  unfold Safe at u
  unfold axis width bend shell at *
  rcases u with u|⟨k, u|⟨q,u⟩⟩ <;> omega

theorem beneath (s : Gate r L x y z R p q w) (hr : 250≤r)
    (m0 : p+q+w≤24) (b : L≤x) (u : Safe r x L C) :
    495000*width x L+11*(3*r-1)*C≤37500000*roof r x L := by
  obtain ⟨t,f⟩:=rebate hr s.hl b (extent s m0) u
  have :=Int.mul_le_mul_of_nonneg_left t (show 0≤r-250 by omega)
  unfold roof;grind

theorem reverseLow (s : Gate r L x y z R p q w) (m0 : 2*q≤p+w) :
    0≤p+q+w-24 ∧ 6*(p+w-2*q)≤15*(p+q+w-24) ∧
    60000*(p+w-2*q)≤150000*(p+q+w-24)+axis r R z-axis r x L := by
  have a:=s.hp;have b:=s.hw;have e:=s.lo;have f:=s.hi;have t:=s.t
  have g:=rawLevels s;unfold rank at g
  have hr:=s.hr
  have yy : 24*r-6≤2*y := by have :=s.start;omega
  have add : q*(x+z)≤(p+w)*(2*r*q-y) := by have :=s.e;have :=s.f;grind
  have v : 0≤2*r*q-y := by
    by_cases d : 2*r*q-y<0
    · have :=Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤p+w by omega) (show 2*r*q-y≤0 by omega)
      have :=Int.mul_pos s.hq (show 0<x+z by have :=s.hx; have :=s.hz;omega)
      omega
    omega
  have j : 235≤5*(p+q+w-24)+25*q := by
    by_cases u : 9≤q
    · omega
    apply Classical.byContradiction; intro c
    by_cases e8 : q=8
    · have z0:=Int.mul_le_mul_of_nonneg_right (show p+w≤22 by omega) v
      subst q;omega
    have z0:=Int.mul_le_mul_of_nonneg_right (show p+w≤34 by omega) v
    have : q=6 ∨ q=7 := by omega
    rcases this with rfl|rfl <;>omega
  unfold axis;omega

end E612.Alder
