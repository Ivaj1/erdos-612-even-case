import ChannelBase
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

def Room (N : Int) (c b : Rat) : Prop :=
  -1≤2*c ∧ (N:Rat)*c≤1 ∧ c≤b ∧ 0≤b ∧ 2*b≤1

def Faces (N a d m : Int) : Prop :=
  -a≤2*m ∧ d-a≤2*m ∧ a+d≤N*m ∧ 2*a+N*d≤2*N*m

theorem pass {a d : Int} (hn : 2≤N) (hm : 1≤m) (v : Faces N a d m)
    (g : Room N c b) : (a:Rat)*c+(d:Rat)*b≤(m:Rat) := by
  rcases g with ⟨cl,ch,g,bl,bh⟩
  rcases v with ⟨v1,v2,v3,v4⟩
  have ia {i k : Int} (h : i≤k) : 0≤(k:Rat)-(i:Rat) :=
    by have := Rat.intCast_le_intCast.mpr h;grind
  have mp : 0≤(m:Rat) := by have := ia hm;grind
  have np : 0<(N:Rat) := by have := ia hn;grind
  have z := Rat.mul_nonneg (show 0≤1-(N:Rat)*c by grind) mp
  by_cases h : 0≤a
  · have aa : 0≤(a:Rat) := Rat.intCast_nonneg.mpr h
    by_cases j : 0≤d
    · have := Rat.mul_nonneg aa (show 0≤1-(N:Rat)*c by grind)
      have := Rat.mul_nonneg (Rat.intCast_nonneg.mpr j) (show 0≤1-2*b by grind)
      have := Rat.mul_nonneg (Rat.le_of_lt np)
        (Rat.mul_nonneg (Rat.intCast_nonneg.mpr j) (show 0≤1-2*b by grind))
      have := ia v4
      apply Rat.le_of_mul_le_mul_left _ np;grind
    have dd : 0≤-(d:Rat) := by have := ia (show d≤0 by omega);grind
    have := Rat.mul_nonneg bl dd
    by_cases k : 0≤c
    · have := Rat.mul_nonneg (show 0≤b-c by grind) dd
      have := Rat.mul_nonneg (ia v3) k;grind
    have := Rat.mul_nonneg aa (show 0≤-c by grind);grind
  have aa : 0≤-(a:Rat) := by have := ia (show a≤0 by omega);grind
  have := Rat.mul_nonneg aa (show 0≤1+2*c by grind)
  by_cases j : 0≤d
  · have := Rat.mul_nonneg (Rat.intCast_nonneg.mpr j) (show 0≤1-2*b by grind)
    have := ia v2;grind
  have := Rat.mul_nonneg (show 0≤-(d:Rat) by have :=ia (show d≤0 by omega);grind) bl
  have := ia v1;grind

theorem safe (s : Window t r L x y z R p q w) (hm : 1≤p+q+w-3*t)
    (la : 2*x<wall t r ∨ 2*R<wall t r) (lb : 2*z<wall t r ∨ 2*L<wall t r)
    (o : ¬odd t p q w) :
    Faces (span t) (q-w) (p-q) (p+q+w-3*t) := by
  have ht := (range s).1;have hp := s.hp;have hw := s.hw;have hq := s.hq
  have high : t≤q ∨ 3*t-2*q<p+q+w-3*t := by
    by_cases h : p+q+w-3*t≤3*t-2*q
    · exact Or.inl (clearQ s h)
    omega
  have xh : w≤q → 3*t-2*q+2≤p+q+w-3*t+w := by
    intro v
    by_cases z0 : p+q+w-3*t+w≤3*t-2*q+1
    · have := (guarded s v hm z0).resolve_right o;omega
    omega
  have zh : p≤q → 3*t-2*q≤p+q+w-3*t+p := by
    intro v
    by_cases z0 : p+q+w-3*t+p<3*t-2*q
    · have := guarded (flip s) v (by omega) (by omega)
      unfold odd at this;omega
    omega
  unfold Faces span
  rcases ht with rfl|rfl|rfl <;> simp <;> omega

theorem field (s : Window t r L x y z R p q w) (hm : 1≤p+q+w-3*t)
    (la : 2*x<wall t r ∨ 2*R<wall t r) (lb : 2*z<wall t r ∨ 2*L<wall t r)
    (g : Room (span t) c b) (e : odd t p q w → 12*c+b≤1) :
    ((q:Rat)-w)*c+((p:Rat)-q)*b≤(p:Rat)+q+w-3*t := by
  by_cases o : odd t p q w
  · have := e o
    rcases o with ⟨rfl,rfl,rfl,rfl⟩;grind
  have n : 2≤span t := by unfold span;grind
  have := pass n hm (safe s hm la lb o) g;grind
end E612.Channel
