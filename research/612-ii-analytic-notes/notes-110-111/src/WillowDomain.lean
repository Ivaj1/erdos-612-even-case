import WillowCross
namespace E612.Willow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
set_option linter.unusedVariables false
variable {r N E X Y Z B D L u v f g h q j i n m : Int}

variable {e y z K : Int}
structure Panel (r e y z : Int) (s : Site N E B) : Prop where
  single : ∀ l : Int, 3≤l → l≤6 → z+e≤l*r → s.Z≤l*s.D+E
  adj : ∀ q h : Int, 1≤q → q≤13 → q<h → h≤10^12 → e*h≤dust r y z q h → pair s q h
  rev : ∀ f g : Int, 1≤f → f≤13 → f<g → g≤10^12 → e*g≤dust r z y f g → opposite s f g
  marked : ∀ Q W : Int, 15≤Q → Q≤16 → 5≤W → W≤9 →
     2*y+e≤3*Q*r → e*W≤dust r y z Q W →
     (Q-W)*s.D-(Q-2)*B≤(2*Q-25)*N+E

structure Range (r e : Int) : Prop where
  pos : 10≤e
  small : 10000000000*e≤r
  big : r≤20000000000*e

theorem choose (s : Range r e)
    (p : 0<q) (t : q≤13) (m : 100*e≤2*q*r-y)
    (h : q<K) (j : K*(2*q*r-y)≤q*z) (w : z≤26*r) :
    ∃ g, Flank r e y z q g K ∧ g≤10^12 := by
  have l:=s.pos;have u:=s.big;have f:=s.small
  have pos : 0<2*q*r-y-e:=by omega
  refine ⟨_,flank (by omega) (by omega) p (by omega) h j,?_⟩
  have :=Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt p)
  have :=Int.mul_le_mul_of_nonneg_right t (show 0≤26*r by omega)
  have : q*z/(2*q*r-y-e)<10^12:=(Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
  omega

theorem middle (s : Site N E B) (v : Panel r e y z s)
    (w : Range r e) (l : 4≤i) (k : i≤11)
    (x : i*r+500*e≤2*z) (a : 2*z+500*e≤(i+1)*r) (b : y+z=26*r) : active s i := by
  have h₀:=w.pos;have h₁:=w.small;have h₂:=w.big
  rcases (show i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change inside s 3 12 1000000000000 16 5
    exact ⟨v.single 3 (by decide) (by decide) (by omega),
      v.adj 12 1000000000000 (by decide) (by decide) (by decide) (by decide) (by unfold dust;omega),
      v.marked 16 5 (by decide) (by decide) (by decide) (by decide) (by omega)
        (by unfold dust;omega)⟩
  · change inside s 3 12 60 16 6
    exact ⟨v.single 3 (by decide) (by decide) (by omega),
      v.adj 12 60 (by decide) (by decide) (by decide) (by decide) (by unfold dust;omega),
      v.marked 16 6 (by decide) (by decide) (by decide) (by decide) (by omega)
        (by unfold dust;omega)⟩
  · change inside s 4 12 36 16 6
    exact ⟨v.single 4 (by decide) (by decide) (by omega),
      v.adj 12 36 (by decide) (by decide) (by decide) (by decide) (by unfold dust;omega),
      v.marked 16 6 (by decide) (by decide) (by decide) (by decide) (by omega)
        (by unfold dust;omega)⟩
  · change inside s 4 12 28 15 8
    exact ⟨v.single 4 (by decide) (by decide) (by omega),
      v.adj 12 28 (by decide) (by decide) (by decide) (by decide) (by unfold dust;omega),
      v.marked 15 8 (by decide) (by decide) (by decide) (by decide) (by omega)
        (by unfold dust;omega)⟩
  · change inside s 5 11 1000000000000 15 8
    exact ⟨v.single 5 (by decide) (by decide) (by omega),
      v.adj 11 1000000000000 (by decide) (by decide) (by decide) (by decide) (by unfold dust;omega),
      v.marked 15 8 (by decide) (by decide) (by decide) (by decide) (by omega)
        (by unfold dust;omega)⟩
  · change inside s 5 11 99 15 9
    exact ⟨v.single 5 (by decide) (by decide) (by omega),
      v.adj 11 99 (by decide) (by decide) (by decide) (by decide) (by unfold dust;omega),
      v.marked 15 9 (by decide) (by decide) (by decide) (by decide) (by omega)
        (by unfold dust;omega)⟩
  · change inside s 6 11 55 15 9
    exact ⟨v.single 6 (by decide) (by decide) (by omega),
      v.adj 11 55 (by decide) (by decide) (by decide) (by decide) (by unfold dust;omega),
      v.marked 15 9 (by decide) (by decide) (by decide) (by decide) (by omega)
        (by unfold dust;omega)⟩
  · change inside s 6 11 41 15 9
    exact ⟨v.single 6 (by decide) (by decide) (by omega),
      v.adj 11 41 (by decide) (by decide) (by decide) (by decide) (by unfold dust;omega),
      v.marked 15 9 (by decide) (by decide) (by decide) (by decide) (by omega)
        (by unfold dust;omega)⟩

theorem beginBand (s : Site N E B) (v : Panel r e y z s) (w : Range r e)
    (a : r+100*e≤z) (m : z+100*e≤2*r) (b : y+z=26*r) :
    ∃ q h f g, Edge s 13072 q h f g := by
  have l:=w.pos;have i:=w.small
  have left : Flank r e y z 13 14 14:=
    ⟨by decide,by decide,by unfold dust;omega,by unfold dust;omega⟩
  obtain ⟨g,right,h⟩:=choose (K:=14) (q:=1) (z:=y) (y:=z) w (by decide) (by decide)
    (by omega) (by decide) (by omega) (by omega)
  exact ⟨13,14,1,g,connector s left right (by omega) (by omega) (by decide) b (by decide)
    (v.adj _ _ (by decide) (by decide) (by decide) (by decide) left.tight)
    (v.rev _ _ (by decide) (by decide) right.big h right.tight) (by omega)⟩

theorem endBand (s : Site N E B) (v : Panel r e y z s) (w : Range r e)
    (a : 3≤i) (c : i≤6)
    (m : 2*i*r+100*e≤z) (j : z+100*e≤2*(i+1)*r) (b : y+z=26*r) :
    ∃ q h f g, Edge s 13034 q h f g := by
  have l:=w.pos;have u:=w.small
  have im : 2*i*r≤z-100*e := by omega
  have jm : z+100*e≤2*i*r+2*r := by grind
  have y₀ : 0≤z ∧ z≤26*r := by
    have :=Int.mul_le_mul_of_nonneg_right a (show 0≤r by omega)
    have :=Int.mul_le_mul_of_nonneg_right c (show 0≤r by omega)
    grind
  have h₁ : 30*(2*(13-i)*r-y)≤(13-i)*z := by
    rcases (show i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega) with rfl|rfl|rfl|rfl <;> omega
  have h₂ : 30*(2*(i+1)*r-z)≤(i+1)*y := by
    rcases (show i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega) with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨h,le,m1⟩:=choose w (by omega) (by omega) (by grind) (by omega) h₁ y₀.2
  obtain ⟨g,ri,m2⟩:=choose w (by omega) (by omega) (by omega) (by omega) h₂ (by omega)
  exact ⟨_,_,_,_,connector s le ri (by omega) (by omega) (by decide) b (by omega)
    (v.adj _ _ (by omega) (by omega) le.big m1 le.tight)
    (v.rev _ _ (by omega) (by omega) ri.big m2 ri.tight) (by omega)⟩

end E612.Willow
