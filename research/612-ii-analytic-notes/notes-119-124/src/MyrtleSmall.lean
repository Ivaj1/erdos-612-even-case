import MyrtleSetup
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem rawSize (s : Gate r L x y z R p q w) (m0 : p+q+w≤24) :
    13≤q ∧ 1≤w ∧ 1≤p ∧ x≤p*r ∧ z≤w*r ∧ x+L≤11*r := by
  have hq:=(rawLevels s).2.2.2.2 (by omega)
  have hp:=s.hp;have hw:=s.hw;have hr:=s.hr
  have b : q*(x+z)≤(p+w)*(2*r*q-y) := by have :=s.e;have :=s.f;grind
  have t:=s.t
  have a : (q-p-w)*(2*r*q-y)≤q*((2*q-24)*r+8-q) := by
    rw [show (2*q-24)*r+8-q=2*r*q-y-(x+z) by grind];grind
  have d : 2*r*q-y≤q*r := by
    have h := Int.mul_le_mul_of_nonneg_right (show 2*q-24≤q-p-w by omega) (show 0≤r by omega)
    have c:=Int.mul_le_mul_of_nonneg_left h (show 0≤q by omega)
    have e:=Int.mul_nonneg (show 0≤q by omega) (show 0≤q-8 by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q-p-w by omega)
    grind
  have l : x≤p*r := by
    have :=Int.mul_le_mul_of_nonneg_left d (show 0≤p by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    have :=s.e;grind
  have u : z≤w*r := by
    have :=Int.mul_le_mul_of_nonneg_left d (show 0≤w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    have :=s.f;grind

  have z1:=Int.mul_le_mul_of_nonneg_right (show p+w≤11 by omega) (show 0≤r by omega)
  rw [Int.add_mul] at z1
  have :=s.lo;omega

theorem rawNarrow (s : Gate r L x y z R p q w) (m0 : p+q+w≤24) (e : w=1) :
    L≤r-6 := by
  obtain ⟨hq,hw,hp,l,u,_⟩:=rawSize s m0
  have hr:=s.hr;have a:=s.lo
  rw [e,Int.one_mul] at u
  have b:=s.f;rw [e] at b
  have c:=s.e;have d:=s.t
  by_cases v : q≥15
  · omega
  have j : q=13 ∨ q=14 := by omega
  by_cases f : p≤7
  · omega
  have k : p=8 ∨ p=9 ∨ p=10 := by omega
  rcases j with rfl|rfl <;> rcases k with rfl|rfl|rfl <;> omega

theorem size (s : Step r L x y z R p q w) (m0 : p+q+w≤24) :
    13≤q ∧ 1≤w ∧ 1≤p ∧ x≤p*r ∧ z≤w*r ∧ x+L≤11*r :=
  rawSize s.toGate m0

theorem narrow (s : Step r L x y z R p q w) (m0 : p+q+w≤24) (e : w=1) :
    L≤r-6 :=
  rawNarrow s.toGate m0 e

theorem span (s : Step r L x y z R p q w) (m0 : p+q+w≤24) :
    4*x≤18*r+9*L ∨ 3*x≤16*r+4*L := by
  obtain ⟨hq,hw,hp,hx0,_,_⟩:=size s (by omega)
  have hr:=s.hr;have hl:=s.hl;have hx:=s.hx
  have u : (q-p)*x≤p*((2*q-24)*r+8-p+L) := by
    have a:=s.lo;have b:=s.t;have c:=s.e
    rw [show (2*q-24)*r+8-p+L=2*r*q-y-x by grind];grind
  by_cases k : w=1
  · have :=s.unitR (by omega) k;omega
  by_cases b : p≤5
  · have :=Int.mul_le_mul_of_nonneg_right b (show 0≤r by omega)
    omega
  have j : q=13 ∨ q=14 ∨ q=15 ∨ q=16 := by omega
  have g : p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
  rcases j with rfl|rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl|rfl <;> omega

theorem short (s : Step r L x y z R p q w) (m0 : p+q+w≤23) :
    5*x≤16*r+8*L ∨ x≤4*r+L+2 := by
  obtain ⟨hq,hw,hp,hx0,_,_⟩:=size s (by omega)
  have hr:=s.hr;have hl:=s.hl;have hx:=s.hx
  have u : (q-p)*x≤p*((2*q-24)*r+8-p+L) := by
    have a:=s.lo;have b:=s.t;have c:=s.e
    rw [show (2*q-24)*r+8-p+L=2*r*q-y-x by grind];grind
  by_cases k : w=1
  · have :=s.unitR (by omega) k;omega
  by_cases b : p≤4
  · have :=Int.mul_le_mul_of_nonneg_right b (show 0≤r by omega)
    omega
  have j : q=13 ∨ q=14 ∨ q=15 ∨ q=16 := by omega
  have g : p=5 ∨ p=6 ∨ p=7 ∨ p=8 := by omega
  rcases j with rfl|rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl|rfl <;> omega

theorem load (s : Step r L x y z R p q w) (m0 : p+q+w≤23) :
    (q-p-w)*x≤p*(2*q-24)*r ∧ 5*x≤28*r ∧ 5*(x+L)≤36*r := by
  obtain ⟨hq,hw,hp,_,_,_⟩:=size s (by omega)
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
    · have :=s.unitR (by omega) k
      have :=narrow s (by omega) k;omega
    have m4:=Int.mul_nonneg (Int.mul_nonneg (show 0≤21-q-p by omega)
      (show 0≤2*q-24 by omega)) (show 0≤r by omega)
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
end E612.Myrtle
