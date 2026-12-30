import GrebeWall
namespace E612.Grebe
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}

theorem extentLoss (s : Gate r L x y z R p q w) (m0 : p+q+w≤23) :
    (q-p-w)*x≤p*(2*q-24)*r ∧ 5*(x-L)≤28*r ∧ 5*(x+L)≤36*r := by
  obtain ⟨hq,hw,hp,_,_,_⟩:=rawSize s (by omega)
  have hr:=s.hr;have hx:=s.hx;have hz:=s.hz
  have h:=s.lo;have t:=s.t
  have u : (q-p-w)*(x+z)≤(p+w)*(2*q-24)*r := by
    have b : q*(x+z)≤(p+w)*(2*r*q-y) := by have :=s.e;have :=s.f;grind
    rw [show 2*r*q-y=(2*q-24)*r+(x+z)+(8-q) by grind] at b
    have :=Int.mul_nonneg (show 0≤p+w by omega) (show 0≤q-8 by omega)
    grind
  have v : (q-p-w)*x≤p*(2*q-24)*r := by
    have l:=Int.mul_le_mul_of_nonneg_left s.e (show 0≤q-p-w by omega)
    have m:=Int.mul_le_mul_of_nonneg_left u (show 0≤p by omega)
    have y0 : q*x≤p*((2*q-24)*r+x+z) := by
      rw [show (2*q-24)*r+x+z=2*r*q-y+(q-8) by grind]
      have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤q-8 by omega)
      have :=s.e;grind
    have :=Int.mul_le_mul_of_nonneg_left y0 (show 0≤q-p-w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    grind
  have m1:=Int.mul_nonneg (show 0≤23-q-p-w by omega) (show 0≤x+z by omega)
  have m2:=Int.mul_nonneg (show 0≤23-q-p-w by omega) (show 0≤x by omega)
  have m3:=Int.mul_nonneg (Int.mul_nonneg (show 0≤23-q-p-w by omega)
    (show 0≤2*q-24 by omega)) (show 0≤r by omega)
  refine ⟨v,?_,?_⟩
  · by_cases k : w=1
    · have xx:=(rawSize s (by omega)).2.2.2.1
      by_cases t1 : p≤5
      · have :=Int.mul_le_mul_of_nonneg_right t1 (show 0≤r by omega);have :=s.hl;omega
      have j : q=13 ∨ q=14 ∨ q=15 ∨ q=16 := by omega
      have g : p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
      have a:=s.e;have b:=s.f;have l:=s.hl;subst w
      rcases j with rfl|rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl|rfl <;> omega
    have m4:=Int.mul_nonneg (Int.mul_nonneg (show 0≤21-q-p by omega)
      (show 0≤2*q-24 by omega)) (show 0≤r by omega)
    have l:=s.hl
    suffices 5*x≤28*r by omega
    apply Int.le_of_mul_le_mul_left _ (show 0<2*q-23 by omega)
    have d : 0≤(q-14)*(10*q-134) := by
      by_cases g : q=13
      · rw [g];decide
      exact Int.mul_nonneg (by omega) (by omega)
    have :=Int.mul_nonneg d (show 0≤r by omega)
    grind
  · have d : 0≤(q-14)*(10*q-138) := by
      by_cases g : q=13
      · rw [g];decide
      exact Int.mul_nonneg (by omega) (by omega)
    have :=Int.mul_nonneg d (show 0≤r by omega)
    have v : 5*(x+z)≤36*r := by
      apply Int.le_of_mul_le_mul_left _ (show 0<2*q-23 by omega)
      grind
    omega
def change (r x L R z : Int) := axis r R z-axis r x L
def speed (p q w : Int) := 2*q-p-w
def bill (p q w : Int) := p+q+w-24

theorem movement (g : Gate r L x y z R p q w) (i : 0<speed p q w) :
    (bill p q w<0 ∨ 0≤150000*bill p q w+change r x L R z) ∧
    (10000*(-(q-w)+4*(q-p))≤change r x L R z ∨
      0≤150000*bill p q w+change r x L R z-13000*speed p q w) ∧
    (bill p q w≤2 ∨ 0≤150000*bill p q w+change r x L R z-13000*speed p q w) := by
  have a:=g.lo;have b:=g.hi;have k:=rawLevels g;unfold rank at k
  have d:=g.hp;have l:=g.hw;have hr:=g.hr
  by_cases v : p=13 ∧ q=11 ∧ w=1
  · have e:=g.e;have f:=g.f;have t:=g.t
    rcases v with ⟨rfl,rfl,rfl⟩
    unfold change axis bill speed;omega
  unfold speed at *
  unfold change axis bill;omega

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

end E612.Grebe
