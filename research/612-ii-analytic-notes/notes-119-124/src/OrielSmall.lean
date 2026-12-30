import OrielSetup
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem size (s : Step r L x y z R p q w) (m0 : p+q+w≤27) :
    14≤q ∧ 2≤w ∧ 2≤p ∧ x≤p*r ∧ z≤w*r ∧ x+L≤13*r := by
  have hq:=(levels s).2.2.2.2.2 (by omega)
  have hp:=s.hp;have hw:=s.hw;have hr:=s.hr
  have b : q*(x+z)≤(p+w)*(2*r*q-y) := by have :=s.e;have :=s.f;grind
  have t:=s.t
  have a : (q-p-w)*(2*r*q-y)≤q*((2*q-27)*r+9-q) := by
    rw [show (2*q-27)*r+9-q=2*r*q-y-(x+z) by grind];grind
  have d : 2*r*q-y≤q*r := by
    have h := Int.mul_le_mul_of_nonneg_right (show 2*q-27≤q-p-w by omega) (show 0≤r by omega)
    have c:=Int.mul_le_mul_of_nonneg_left h (show 0≤q by omega)
    have e:=Int.mul_nonneg (show 0≤q by omega) (show 0≤q-9 by omega)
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
  have bound (Z J K Y : Int) (g : 1≤K) (k0 : 1≤J) (m : J+q+K≤27)
      (v : Z≤K*r) (l0 : r-5≤Y) (e : Y=Z+J-q)
      (c : q*Z+K*y≤2*r*K*q) : 2≤K := by
    by_cases z0 : K=1
    · rw [z0] at c
      have l1 : q=14 ∨ q=15 := by
        by_cases q0 : 16≤q
        · rw [z0,Int.one_mul] at v;omega
        omega
      have s0 : 0≤2*r*q-y := by
        have u :=Int.mul_pos (show 0<q by omega) (show 0<Z by omega)
        grind
      have c0:=Int.mul_le_mul_of_nonneg_right (show 2*q-27≤q-p-w by omega) s0
      rcases l1 with rfl|rfl <;> omega
    omega
  have l1:=bound z p w L hw hp m0 u s.hl s.lo s.f
  have u1:=bound x w p R hp hw (by omega) l s.he s.hi s.e
  have z1:=Int.mul_le_mul_of_nonneg_right (show p+w≤13 by omega) (show 0≤r by omega)
  rw [Int.add_mul] at z1
  have :=s.lo;omega

theorem span (s : Step r L x y z R p q w) (m0 : p+q+w≤27) :
    3*x≤11*(r+L) ∨ x≤6*r+2*L := by
  obtain ⟨hq,hw,hp,_,_,_⟩:=size s m0
  have hr:=s.hr;have hl:=s.hl;have hx:=s.hx
  have u : (q-p)*x≤p*((2*q-27)*r+9-p+L) := by
    have a:=s.lo;have b:=s.t;have c:=s.e
    rw [show (2*q-27)*r+9-p+L=2*r*q-y-x by grind];grind
  have hpos : 0≤(2*q-27)*r+9-p+L := by
    have :=Int.mul_le_mul_of_nonneg_right (show 1≤2*q-27 by omega) (show 0≤r by omega)
    omega
  by_cases l : q≤15
  · have z : q=14 ∨ q=15 := by omega
    by_cases b : 9≤p
    · have := Int.mul_le_mul_of_nonneg_right (show p≤25-q by omega) hpos
      have := Int.mul_nonneg (show 0≤25-q-p by omega) (show 0≤x by omega)
      have := Int.mul_nonneg (show 0≤25-q by omega) (show 0≤p-9 by omega)
      rcases z with rfl|rfl <;> grind
    have := Int.mul_le_mul_of_nonneg_right (show p≤8 by omega) hpos
    have := Int.mul_nonneg (show 0≤8-p by omega) (show 0≤x by omega)
    rcases z with rfl|rfl <;> grind
  right
  have a : (2*q-25)*x≤(25-q)*((2*q-27)*r+9+L) := by
    have :=Int.mul_le_mul_of_nonneg_right (show p≤25-q by omega) hpos
    have :=Int.mul_nonneg (show 0≤25-q-p by omega) (show 0≤x by omega)
    have :=Int.mul_nonneg (show 0≤25-q by omega) (show 0≤p by omega)
    grind
  apply Int.le_of_mul_le_mul_left _ (show 0<2*q-25 by omega)
  have d : 0≤(q-16)*(2*q-33) := by
    by_cases u : q=16
    · rw [u];decide
    exact Int.mul_nonneg (by omega) (by omega)
  have :=Int.mul_nonneg d (show 0≤r by omega)
  have :=Int.mul_nonneg (show 0≤5*q-80 by omega) (show 0≤L by omega)
  grind

theorem load (s : Step r L x y z R p q w) (m0 : p+q+w≤26) :
    (q-p-w)*x≤p*(2*q-27)*r ∧ 4*x≤27*r ∧ 3*(x+L)≤25*r := by
  obtain ⟨hq,hw,hp,_,_,_⟩:=size s (by omega)
  have hr:=s.hr;have hx:=s.hx;have hz:=s.hz
  have h:=s.lo;have t:=s.t
  have u : (q-p-w)*(x+z)≤(p+w)*(2*q-27)*r := by
    have b : q*(x+z)≤(p+w)*(2*r*q-y) := by have :=s.e;have :=s.f;grind
    rw [show 2*r*q-y=(2*q-27)*r+(x+z)+(9-q) by grind] at b
    have :=Int.mul_nonneg (show 0≤p+w by omega) (show 0≤q-9 by omega)
    grind
  have v : (q-p-w)*x≤p*(2*q-27)*r := by
    have l:=Int.mul_le_mul_of_nonneg_left s.e (show 0≤q-p-w by omega)
    have m:=Int.mul_le_mul_of_nonneg_left u (show 0≤p by omega)
    have y0 : q*x≤p*((2*q-27)*r+x+z) := by
      rw [show (2*q-27)*r+x+z=2*r*q-y+(q-9) by grind]
      have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤q-9 by omega)
      have :=s.e;grind
    have :=Int.mul_le_mul_of_nonneg_left y0 (show 0≤q-p-w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    grind
  have m1:=Int.mul_nonneg (show 0≤26-q-p-w by omega) (show 0≤x+z by omega)
  have m2:=Int.mul_nonneg (show 0≤26-q-p-w by omega) (show 0≤x by omega)
  have m3:=Int.mul_nonneg (Int.mul_nonneg (show 0≤26-q-p-w by omega)
    (show 0≤2*q-27 by omega)) (show 0≤r by omega)
  have m4:=Int.mul_nonneg (Int.mul_nonneg (show 0≤24-q-p by omega)
    (show 0≤2*q-27 by omega)) (show 0≤r by omega)
  refine ⟨v,?_,?_⟩
  · apply Int.le_of_mul_le_mul_left _ (show 0<2*q-26 by omega)
    have d : 0≤(q-15)*(4*q-63) := by
      by_cases g : q≤15
      · have := Int.mul_nonneg (show 0≤15-q by omega) (show 0≤63-4*q by omega);grind
      exact Int.mul_nonneg (by omega) (by omega)
    have :=Int.mul_nonneg d (show 0≤r by omega)
    grind
  · have d : 0≤(q-16)*(6*q-91) := by
      by_cases g : q≤15
      · have :=Int.mul_nonneg (show 0≤16-q by omega) (show 0≤91-6*q by omega);grind
      exact Int.mul_nonneg (by omega) (by omega)
    have :=Int.mul_nonneg d (show 0≤r by omega)
    have v : 3*(x+z)≤25*r := by
      apply Int.le_of_mul_le_mul_left _ (show 0<2*q-26 by omega)
      grind
    omega
end E612.Oriel
