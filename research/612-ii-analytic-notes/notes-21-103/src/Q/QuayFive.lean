import QuayStage
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


open scoped Classical
theorem doubleBill (s : Step r L x y z R p q w) (i : L≤x) (j : R≤z)
    (b0 : 0≤b) (h : p+q+w≤26 → 4*(x-L)≤d*b ∧ d*(27-p-q-w)≤2*(2*q-p-w))
    (dd : 0<d) :
    Sea.bill (x-L) (z-R) (p+q+w-27)≤(b:Rat) := by
  unfold Sea.bill
  split
  · obtain ⟨f,g⟩:=h (by omega)
    have :=(lowTotal s (by omega)).1
    have :=s.left;have :=s.right;have :=s.hp;have :=s.hw
    obtain ⟨a,_,t⟩:=sliceData (by omega : 0≤x-L) (by omega : 0≤z-R) (by omega)
    have u:=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr g) a
    have :=Rat.intCast_le_intCast.mpr f
    have :=congrArg (fun z : Int => (z:Rat)) (by omega : 2*q-p-w=x-L+(z-R))
    have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr
      (by omega : d*(27-p-q-w)≤2*(x-L+(z-R)))) a
    apply Rat.le_of_mul_le_mul_left _ (by have :=Rat.intCast_lt_intCast.mpr dd;grind : 0<(d:Rat))
    grind
  have :=Rat.intCast_le_intCast.mpr (by omega : -(p+q+w-27)≤b)
  grind


theorem speed (s : Stage r A B C D p q w k N) (t : 0<k)
    (a : d*(27-p-q-w)≤2*(2*q-p-w)) : d*k≤2*((A-B)-(C-D)) := by
  obtain ⟨i,j⟩:=ratio s
  have :=Lake.first s
  have :=Int.mul_le_mul_of_nonneg_right a s.debit
  apply Int.le_of_mul_le_mul_left _ (by omega : 0<27-p-q-w)
  grind

theorem basePay (j : zone r A B) (h : 4*(A-B)≤11*b) : funded r A B b := by
  apply relay (P:=fun x L c => zone r x L ∧ 4*(x-L)≤11*c) _ _ ⟨j,h⟩
  · intro A B C D p q w k N s b t
    refine Or.inr ⟨(pass s t.1).1,?_⟩
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s;omega
    obtain ⟨y,z,R,u,_⟩:=s.step
    have :=speed s (by omega) (limits u.toStep s.start t.1 (by omega)).1;omega
  intro L x y z R p q w u a i b t
  exact doubleBill (d:=11) u.toStep a i (by omega)
    (fun v => ⟨t.2,(limits u.toStep a t.1 v).1⟩) (by decide)

theorem eightGain (s : Stage r A B C D p q w k N) (g : zone r A B) :
    coin r A B+328*k≤coin r C D := by
  have :=Lake.first s
  by_cases d : 0<k
  · have l : 328≤fare r A p q w := by unfold fare;(repeat' split) <;> omega
    have :=Int.mul_le_mul_of_nonneg_right l s.debit
    have :=pay s g d;omega
  have :=(pass s g).2;omega

theorem rush (s : Step r L x y z R p q w) (a : L≤x) (i : zone r x L)
    (g : p+q+w≤26) (f : 2*q-p-w<8*(27-p-q-w)) :
    4*(27*x+39*L)≤583*r-1540 := by
  obtain ⟨_,_,_,_,u⟩:=upperClip s g
  have :=s.hp;have :=s.hw;have :=lowTotal s (by omega)
  have :=s.left;have :=s.hr
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega)
    with rfl|rfl|rfl|rfl|rfl|k
  · have :=u 1 1 10 4 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases c : 5≤p
    · have :=u 27 39 291 6 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 1 0 4 6 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 7 9 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 6 11 (by decide) (by decide) (by omega) (by omega);omega
  · have :=u 1 1 5 13 (by decide) (by decide) (by omega) (by omega);omega
  have :=(capR s g).1
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p+w≤3) (by omega : 0≤r);omega

end E612.Quay
