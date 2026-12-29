import SeaFast
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


theorem finishBill (s : Step r L x y z R p q w) (i : L≤x) (j : R≤z)
    (b0 : 0≤b) (h : p+q+w≤26 → 2*(x-L)≤d*b ∧ d*(27-p-q-w)≤2*q-p-w)
    (dd : 0<d) :
    bill (x-L) (z-R) (p+q+w-27)≤(b:Rat) := by
  unfold bill
  split
  · obtain ⟨f,g⟩:=h (by omega)
    have :=(lowTotal s (by omega)).1
    have :=s.left;have :=s.right;have :=s.hp;have :=s.hw
    obtain ⟨a,_,t⟩:=sliceData (by omega : 0≤x-L) (by omega : 0≤z-R) (by omega)
    have u:=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr g) a
    have :=Rat.intCast_le_intCast.mpr f
    have :=congrArg (fun z : Int => (z:Rat)) (by omega : 2*q-p-w=x-L+(z-R))
    have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr
      (by omega : d*(27-p-q-w)≤x-L+(z-R))) a
    apply Rat.le_of_mul_le_mul_left _ (by have :=Rat.intCast_lt_intCast.mpr dd;grind : 0<(d:Rat))
    grind
  have :=Rat.intCast_le_intCast.mpr (by omega : -(p+q+w-27)≤b)
  grind

def funded (r A B b : Int) := ∀ C D k N (o : Nat) y z R p q w,
  Descent r A B C D k N o → Window r D C y z R p q w → R≤z →
  bill (C-D) (z-R) (p+q+w-27)≤((b-2*k:Int):Rat)

theorem basic (j : wall r A B) (h : 2*(A-B)≤10*b) : funded r A B b := by
  intro C D k N o y z R p q w s u i
  obtain ⟨g,f⟩:=baseTen s j
  have d : D≤C := (Bank.ends (Lake.forget (Lake.descent s).1)).2.1
  exact finishBill (d:=10) u.toStep d i (by omega) (fun v => ⟨by omega,ten u.toStep v d g⟩) (by decide)

theorem quick (s : Step r L x y z R p q w) (g : p+q+w≤26)
    (j : fence r x L) (i : 6*r-12<x) (v : 19*(27-p-q-w)≤2*q-p-w) :
    22*(27-p-q-w)≤2*q-p-w := by
  have h:=slow s g j v
  have :=s.hp;have :=s.hr;have :=two s g j.1.1;have :=(lowTotal s (by omega)).1
  obtain ⟨_,_,_,_,u⟩:=upperClip s g
  by_cases f : q=15
  · subst q
    have :=u 1 0 8 4 (by decide) (by decide) (by omega) (by omega);omega
  have :=(capR s g).2
  by_cases d : p≤2
  · have :=Int.mul_le_mul_of_nonneg_right d (by omega : 0≤r);omega
  by_cases a : 27-p-q-w≤1 <;> omega
end E612.Sea
