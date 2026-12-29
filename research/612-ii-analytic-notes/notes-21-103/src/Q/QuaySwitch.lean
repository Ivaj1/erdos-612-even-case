import QuayUpper
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def outer (r x L b : Int) :=
  80≤r ∧ zone r x L ∧ 1458*r-4269≤2*coin r x L+697*b ∧
  (2*(x-L)+6*r-165≤19*b ∨ 200*(x-L)+441*r+360≤1900*b)

theorem floors (i : outer r x L b) : guard r x L b := by
  obtain ⟨hr,j,c,v⟩:=i
  have :=j.2.2
  exact ⟨hr,j,by omega,by unfold hinge;omega⟩

theorem before (s : Step r L x y z R p q w) (a : L≤x) (i : outer r x L b)
    (g : p+q+w≤26) (f : 2*q-p-w<19*(27-p-q-w)) (d : 5*(x+4*L)<48*r) :
    upper r x L b := by
  refine ⟨floors i,?_⟩
  obtain ⟨hr,j,c,v⟩:=i
  have :=plain j
  unfold coin cut at c
  obtain ⟨_,_,_,_,u⟩:=upperClip s g
  have :=s.hp;have :=s.hw;have :=lowTotal s (by omega)
  have :=s.left
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega)
    with rfl|rfl|rfl|rfl|rfl|k
  · have :=(limits s a j g).2.2
    have :=u 1 0 10 2 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases h : w=1
    · have :=u 1 5 14 5 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 1 0 8 5 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases h : w=1
    · have :=u 57 81 537 7 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 1 0 7 7 (by decide) (by decide) (by omega) (by omega)
    by_cases h0 : 100*(x-L)+60*r≤575*b
    · exact h0
    rcases (show r-b=20 ∨ r-b=21 by omega) with f|f
    all_goals rcases (show L-r=13 ∨ L-r=14 ∨ L-r=15 by omega) with l|l|l <;> first | omega | rcases (show 5*r-x=7 ∨ 5*r-x=8 ∨ 5*r-x=9 by omega) with h2|h2|h2 <;> omega
  · by_cases h : w=1
    · have :=u 57 81 480 9 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 1 0 6 9 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 0 6 11 (by decide) (by decide) (by omega) (by omega);omega
  by_cases h : q=19
  · subst q
    have :=u 1 0 5 13 (by decide) (by decide) (by omega) (by omega);omega
  have :=(capR s g).2
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p≤4) (by omega : 0≤r);omega

theorem inside (a : L≤x) (i : outer r x L b) (d : 48*r≤5*(x+4*L)) (j : 2*x≤13*r) :
    Cove.ten r x L b ∨ (Cove.door r x L ∧ 703*r-1900≤50*(x+4*L)+275*b) := by
  obtain ⟨hr,h,c,v⟩:=i
  unfold coin cut at c
  have t:=(Cove.plain (by omega) j d).1
  by_cases k : 2*(x-L)≤10*b
  · exact Or.inl ⟨t,k,by omega⟩
  exact Or.inr ⟨t,by omega⟩

end E612.Quay
