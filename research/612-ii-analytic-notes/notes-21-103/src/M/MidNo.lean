import MidBlocks
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}


variable {P : Price} {K c : Int}
open Seams Loop Mixed

theorem redCenter (h : zone r k c) : safe r 5 (29843*k+1) (29843*k-9) 5 15 5 := by
  unfold zone at h
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem inner (h : zone r k c) (s : small r K P) :
    2*K≤skew P (29843*k+1) (29843*k-9) := by
  have a := s (redCenter h).1 (by decide)
  unfold skew
  grind

theorem entry (h : zone r k c) :
    1≤131600*k-5+12*c ∧ 1≤6800*k-3+c ∧ full r (131600*k-5+12*c) (6800*k-3+c) ∧
    arm r (131600*k-5+12*c) (6800*k-3+c)≤0 := by
  unfold zone at h
  refine ⟨by omega,by omega,by unfold full;omega,?_⟩
  have u : room2 r (131600*k-5+12*c) (6800*k-3+c)≤28 := by unfold room2;omega
  unfold arm reserve
  rw [show max 0 (room2 r (131600*k-5+12*c) (6800*k-3+c)-30)=0 by omega,Int.mul_zero]
  omega

theorem starts (b : bank r K P) (hk : 0<K) (hr : 16≤r)
    (a : 1≤A) (u : 1≤B) (e : full r A B) (v : arm r A B≤0) :
    skew P A B≤0 := by
  have h := (b a u e).1
  have h' := (b u a (by unfold full at *;omega)).2
  have := Int.mul_le_mul_of_nonneg_left v (show 0≤K by omega)
  apply Int.le_of_mul_le_mul_left (a:=denom r) _ (by unfold denom;omega)
  unfold skew;grind

theorem falling (h : zone r k c) (hk : 0<K) (b : bank r K P) (s : small r K P) :
    10*skew P (45984*k-5) (13702*k-3) <
      (32282*k-2)*skew P (29843*k+1) (29843*k-9) := by
  obtain ⟨i,j,l,t⟩ := entry h
  have p := access h s
  have o := inner h s
  unfold zone at h
  have := starts b hk (by omega) i j l t
  have := Int.mul_le_mul_of_nonneg_left o (show 0≤32282*k-2 by omega)
  have := Int.mul_pos hk (show 0<32282*k-2-10*(3068*k+c) by omega)
  grind

def radialConvex (r : Int) (P : Price) : Prop :=
  ∀ {A B C D : Int}, 1≤B → 1≤D → B<A → A-B≤C-D → A+B=C+D →
    full r A B → full r C D → (C-D)*skew P A B ≤ (A-B)*skew P C D

theorem excluded (h : zone r k c) (hk : 0<K) (b : bank r K P) (s : small r K P)
    (e : radialConvex r P) : False := by
  have z := falling h hk b s
  unfold zone at h
  have f := e (A:=29843*k+1) (B:=29843*k-9) (C:=45984*k-5) (D:=13702*k-3)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold full;omega) (by unfold full;omega)
  grind

theorem excludeEventually (hr : 1730000≤r) (hk : 0<K) (b : bank r K P) (s : small r K P)
    (e : radialConvex r P) : False := by
  obtain ⟨k,c,h⟩ := existsZone hr
  exact excluded h hk b s e

end E612.Mid
