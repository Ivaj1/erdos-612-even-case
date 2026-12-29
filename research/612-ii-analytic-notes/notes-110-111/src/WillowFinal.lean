import WillowDomain
namespace E612.Willow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
set_option linter.unusedVariables false
variable {r N E X Y Z B D L u v f g h q j i n m : Int}

variable {e z y : Int} {F : Int → Int}

theorem localTest (s : Site N E B) (v : Panel r e y z s)
    (w : Range r e) (l : 2≤i) (k : i≤25)
    (x : i*r+500*e≤2*z) (a : 2*z+500*e≤(i+1)*r) (b : y+z=26*r) :
    test N E B i := by
  have h₀:=w.pos;have h₁:=w.small
  refine ⟨s,?_⟩
  by_cases t : i<4
  · left;refine ⟨t,beginBand s v w ?_ ?_ b⟩
    · rcases (show i=2 ∨ i=3 by omega) with rfl|rfl <;> omega
    rcases (show i=2 ∨ i=3 by omega) with rfl|rfl <;> omega
  right;by_cases u : i≤11
  · exact Or.inl ⟨by omega,u,middle s v w (by omega) u x a b⟩
  have g := Int.mul_le_mul_of_nonneg_right (show 4*(i/4)≤i by omega) (show 0≤r by omega)
  have d := Int.mul_le_mul_of_nonneg_right (show i+1≤4*(i/4+1) by omega) (show 0≤r by omega)
  exact Or.inr ⟨by omega,endBand (i:=i/4) s v w (by omega) (by omega)
    (by grind) (by grind) b⟩

structure Profile (r N E : Int) (F : Int → Int) : Prop where
  large : 10^12≤r
  pos : 0<N
  ends : 10000*(F (r+24*(r/2))-F r)≤r*N
  near : ∀ j, r≤j → j<13*r → -100*N≤F (j+1)-F j
  all : ∀ j, r≤j → j<13*r →
    ∃ s : Site N E (F (j+1)-F j), Panel r (r/10000000000) (26*r-j) j s

theorem noProfile : ¬Profile r N E F := by
  intro v
  have a:=v.large
  have b : Range r (r/10000000000):=⟨by omega,by omega,by omega⟩
  let R:=r/2
  let g:=r/10000000
  have s₀ : r-1≤2*R := by unfold R;omega
  have s₁ : 2*R≤r := by unfold R;omega
  have s₂ : 0≤g ∧ 10000000*g≤r ∧ r-10000000≤10000000*g := by unfold g;omega
  have size (i : Int) (u : 0≤i) (w : i<24) :
      0≤i*R ∧ i*R+R≤12*r ∧ i*r-23≤2*(i*R) ∧ 2*(i*R)≤i*r := by
    have :=Int.mul_nonneg u (show 0≤R by omega)
    have :=Int.mul_le_mul_of_nonneg_right (show i≤23 by omega) (show 0≤R by omega)
    have :=Int.mul_le_mul_of_nonneg_left s₀ u
    have :=Int.mul_le_mul_of_nonneg_left s₁ u
    grind
  apply obstruction (r:=r) (F:=F) (E:=E) (N:=N) (g:=g) (R:=R)
  refine ⟨v.pos,by omega,by omega,by omega,v.ends,?_,?_⟩
  · intro i l t j low high
    have :=size i l t
    exact v.near j (by omega) (by omega)
  intro i l t j low high
  have :=size i l t
  obtain ⟨s,vs⟩:=v.all j (by omega) (by omega)
  have g₀ : 500*(r/10000000000)+23≤2*g:=by omega
  exact localTest s vs b (by omega) (by omega) (by grind) (by grind) (by omega)


end E612.Willow
