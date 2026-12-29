import LagoonRate
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

def due (p q w : Int) := 12*(q-w)-102*(q-p)

theorem lowQ (s : Step r L x y z R p q w) (g : 2*x≤15*r) (d : w≤q) : 10≤q := by
  by_cases a : 10≤q
  · exact a
  have t := flat s d
  have :=s.hp;have :=s.hr;have :=(low s).1;have :=s.hx
  have b:=Int.mul_le_mul_of_nonneg_right g (show 0≤p by omega)
  have f:=Int.mul_pos s.hp (show 0<r-2 by omega)
  have :=Int.mul_nonneg (show 0≤q-w by omega) (show 0≤x by omega)
  rcases (show q=7 ∨ q=8 ∨ q=9 by omega) with rfl|rfl|rfl <;> grind

theorem unusual (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (u : 27≤p+q+w) (d : due p q w>102*(p+q+w-27)) :
    10≤q ∧ q≤13 ∧ w≤q ∨
    11*r<2*x ∧ due p q w≤246*(p+q+w-27) := by
  have :=s.hp;have :=s.hw;have :=s.hr;have :=low s;have :=cliff s a
  unfold due at *
  by_cases v : w≤q
  · have :=lowQ s g v;omega
  rcases (show q=7 ∨ q=8 ∨ 9≤q by omega) with rfl|rfl|f <;> omega

theorem expensive (s : Step r L x y z R p q w) (a : L≤x) (g : 2*x≤15*r)
    (u : 27≤p+q+w) (d : due p q w>102*(p+q+w-27)) :
    11*r<2*x ∧ due p q w≤246*(p+q+w-27) ∨
    0<arch r x L ∧ due p q w≤174*(p+q+w-27) ∨
    0<wall r x L ∧ due p q w≤150*(p+q+w-27) ∨
    9*r<4*x ∧ due p q w≤126*(p+q+w-27) ∨
    8*r<5*x ∧ due p q w≤118*(p+q+w-27) ∨
    r<x ∧ due p q w≤111*(p+q+w-27) := by
  rcases unusual s a g u d with ⟨l,h,f⟩|t
  case inr => exact .inl t
  have :=s.hp;have :=s.hw;have :=s.hr;have :=low s
  have b (c d : Int) (cc : 1≤c) : c*x≤d*r → c*p*(27-2*q)<d*(p+w-q) :=
    line s l h f cc
  have t1:=b 2 15 (by omega) g
  have t2:=b 2 11 (by omega)
  have t3:=b 3 10 (by omega)
  have t4:=b 4 9 (by omega)
  have t5:=b 5 8 (by omega)
  have t6:=b 1 1 (by omega)
  have :=(orderFlags (x:=x) s.hr s.hL).2.2
  have e : q=13 → w=1 → p=15 → 0<arch r x L := by
    rintro rfl rfl rfl
    have :=flat s f; have :=s.last;have :=s.left;have :=s.triple;unfold arch;omega
  have i : q=13 → w=1 → p=18 → 0<wall r x L := by
    rintro rfl rfl rfl
    have :=flat s f;have :=s.last;have :=s.left;have :=s.triple;unfold wall;omega
  unfold due at *
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl
  all_goals first | omega | by_cases j : w=1 <;> omega

theorem receive (s : Step r L x y z R p q w) (a : L≤x) (g : 2*x≤15*r)
    (u : 27≤p+q+w) : due p q w≤slope r x L*(p+q+w-27) := by
  have b:=bounds (x:=x) s.hr s.hL
  have pay : ∀ i : Int, i≤slope r x L → due p q w ≤ i*(p+q+w-27) →
      due p q w≤slope r x L*(p+q+w-27) :=
    fun i j t => Int.le_trans t (Int.mul_le_mul_of_nonneg_right j (by omega))
  by_cases d : due p q w≤102*(p+q+w-27)
  · exact pay _ b.1 d
  rcases expensive s a g u (by omega) with
    ⟨k,t⟩|⟨k,t⟩|⟨k,t⟩|⟨k,t⟩|⟨k,t⟩|⟨k,t⟩
  all_goals exact pay _ (by omega) t
end E612.Lagoon
