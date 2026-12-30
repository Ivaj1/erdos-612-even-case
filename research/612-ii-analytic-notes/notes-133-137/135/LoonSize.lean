import LoonSetup
namespace E612.Loon
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}

theorem bounds (s : Gate r L x y z R p q w) (b : p+q+w≤n) (c : n≤21) :
    11≤q ∧ q≤n-2 ∧
    (2*q-n)*(x+z) ≤ (n-q)*((2*q-21)*r+7-q) ∧
    (2*q-n)*x ≤ (n-1-q)*((2*q-21)*r+7-q) ∧
    (2*q+1-n)*x ≤ (n-1-q)*((2*q-21)*r+7-(n-1-q)+L) := by
  have hq:=(rawLevels s).2.2.2.2 (by omega)
  have hp:=s.hp;have hw:=s.hw;have hr:=s.hr;have hx:=s.hx
  have hz:=s.hz;have h:=(s.lo);have t:=s.t
  have hrq:=Int.mul_le_mul_of_nonneg_left (show 11≤q by omega) (show 0≤r by omega)
  have eq : (2*q-21)*r+7-q=2*r*q-y-(x+z) := by grind
  have h1 : 0≤2*r*q-y := by grind
  have a : (2*q-n)*(x+z) ≤ (n-q)*((2*q-21)*r+7-q) := by
    have :=Int.mul_le_mul_of_nonneg_right (show p+w≤n-q by omega) h1
    rw [eq];have :=s.e;have :=s.f;grind
  refine ⟨hq,by omega,a,?_,?_⟩
  · have b1 : q*x≤(n-1-q)*(2*r*q-y) := by
      have :=Int.mul_le_mul_of_nonneg_right (show p≤n-1-q by omega) h1
      have :=s.e;grind
    have h2:=Int.mul_le_mul_of_nonneg_left b1 (show 0≤2*q-n by omega)
    have h3:=Int.mul_le_mul_of_nonneg_left a (show 0≤n-1-q by omega)
    rw [eq] at h3 ⊢
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    clear a;grind
  · have h2:=Int.mul_nonneg (show 0≤n-1-q-p by omega)
        (show 0≤2*r*q-y-(n-1-q) by grind)
    rw [show (2*q-21)*r+7-(n-1-q)+L=2*r*q-y-x+p-(n-1-q) by grind]
    have :=s.e;grind

theorem size (s : Gate r L x y z R p q w) (b : p+q+w≤21) :
    x+L≤10*r-42 ∧ x≤9*(r-4) ∧
    ((2*x≤9*(r-2+L)) ∨ (x≤6*r-2+2*L ∧ x≤8*r-12)) ∧
    (q=11 → 2*x≤9*(r-2+L)) := by
  obtain ⟨hq,h0,A,B,C⟩:=bounds s b (by omega)
  have :=s.hr;have :=s.lo;have :=s.hl;have :=s.hw
  have l : q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 := by omega
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem loss (s : Gate r L x y z R p q w) (b : p+q+w≤20) :
    20*(x-L)≤101*(r-1) := by
  obtain ⟨hq,h0,A,B,C⟩:=bounds s b (by omega)
  have :=s.hr;have :=s.hl
  have l : q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 := by omega
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
end E612.Loon
