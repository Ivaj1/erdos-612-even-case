import CoveSlow
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def reserve (r x L h : Int) := 12*(2*x+8*L)-pay4 r x h
def barrier (r x L h : Int) :=
    2*(x+h)≤15*r ∧ 12*(24*(x+h)+10*(3*r-6))<14*Lake.credit r x L h ∧
    24*48*r≤5*reserve r x L h

theorem none (r A B : Int) : barrier r A B 0 ↔ door r A B := by
  unfold barrier door reserve Lake.credit
  rw [Lake.zero,Sea.nil4];omega

theorem floor (i : 0≤h) : 0≤pay4 r x h := by unfold pay4 fee;omega

theorem raised (i : 0≤h) (j : barrier r x L h) : door r x L := by
  have :=floor (r:=r) (x:=x) i
  have :=Lake.charge (r:=r) (x:=x) i
  unfold barrier reserve Lake.credit at j
  unfold door;omega

theorem single (s : Step r L x y z R p q w) (a : L≤x)
    (b : 0≤h) (v : p+q+w-27≤h) (g : barrier r x L h) :
    barrier r R z (h-(p+q+w-27)) ∧ reserve r x L h≤reserve r R z (h-(p+q+w-27)) := by
  obtain ⟨i,j⟩:=book s a b v
  have :=Lake.localCost s a
  have :=Lake.charge (r:=r) (x:=R) (by omega : 0≤h-(p+q+w-27))
  have :=Lake.horizontal s a
  have x0:=raised b g
  have hr:=s.hr;have :=s.right;have :=s.left
  have b1 : x+3*r-6<14*z := by unfold barrier Lake.credit at *;omega
  have f : 0≤8*(q-p)-2*(q-w)+Sea.charge r x*(p+q+w-27) := by
    by_cases h0 : 27≤p+q+w
    · exact win s a x0.1 b1 h0
    by_cases slow0 : 2*q-p-w<19*(27-p-q-w)
    · have hL:=(slow s (by omega) a x0 slow0).1.1
      have :=lowTotal s (by omega)
      exact Sea.losses s (by omega) (by omega)
    have :=fast s (by omega) a x0 (by omega)
    unfold Sea.charge;(repeat' split) <;> omega
  have :=Sea.transfer4 (r:=r) (R:=R) (x:=x) (by omega) b v (by omega)
  unfold barrier reserve at *
  omega

theorem late (t : Below r A B C D M N h) (g : barrier r A B h) :
    reserve r A B h≤reserve r C D (h-M) ∧ barrier r C D (h-M) := by
  induction t with
  | @stop A B h a b => simp [g]
  | @move L x y z R p q w C D M N h a b s t ih =>
    have h0 : p+q+w-27≤h := by have :=(roof t).1;omega
    obtain ⟨d,f⟩:=single s.toStep a b h0 g
    obtain ⟨i,j⟩:=ih d
    rw [show h-(p+q+w-27+M)=h-(p+q+w-27)-M by omega]
    exact ⟨Int.le_trans f i,j⟩

theorem tailBound (s : Step r L x y z R p q w) (a : L≤x)
    (b : 0≤h) (v : p+q+w-27+h≤0) (g : barrier r x L 0) : barrier r R z h := by
  have :=(single s a (by omega : (0:Int)≤0) (by omega) g).1
  have :=Sea.smallerPay (r:=r) (A:=R) b (show h≤0-(p+q+w-27) by omega)
  have f : pay4 r R h≤pay4 r R (0-(p+q+w-27)) := by unfold pay4 fee;omega
  unfold barrier reserve Lake.credit at *;omega
end E612.Cove
