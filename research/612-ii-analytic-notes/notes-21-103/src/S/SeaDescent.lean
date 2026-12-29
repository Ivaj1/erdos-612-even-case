import SeaLoss
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def root (r x L h : Int) := 2*(x+h)≤15*r ∧ 12*(x+h+10*r)≤credit r x L h

theorem nextRoot (s : Step r L x y z R p q w) (a : L≤x)
    (b : 0≤h) (v : p+q+w-27≤h) (g : root r x L h) :
    root r R z (h-(p+q+w-27)) ∧ r≤z ∧ 2*x≤15*r := by
  obtain ⟨i,j⟩:=book s a b v
  have :=Lake.localCost s a
  have :=Lake.charge (r:=r) (x:=R) (by omega : 0≤h-(p+q+w-27))
  unfold root credit at *
  omega

def pay4 (r x h : Int) := 12*12*h + 3*fee (12*(15*r/7)) x h + 7*fee (12*(13*r/2)) x h

theorem transfer4 (hr : 0≤r) (i : 0≤h) (j : m≤h) (l : R≤x+m) :
    pay4 r R (h-m)≤pay4 r x h-12*(charge r x*m) := by
  have := shift i j l (12*(15*r/7))
  have := shift i j l (12*(13*r/2))
  unfold pay4 charge
  (repeat' split) <;> omega

theorem late (t : Below r A B C D M N h) (g : root r A B h) :
    12*(2*A+8*B)-pay4 r A h≤12*(2*C+8*D)-pay4 r C (h-M) ∧ r≤D := by
  induction t with
  | @stop A B h a b =>
    have :=Lake.charge (r:=r) (x:=A) b
    unfold root credit at g
    simp;omega
  | @move L x y z R p q w C D M N h a b s t ih =>
    have h0 : p+q+w-27≤h := by have :=(roof t).1;omega
    obtain ⟨gg,f,d⟩:=nextRoot s.toStep a b h0 g
    have :=ih gg
    have :=localCost s.toStep a f d
    have :=horizontal s.toStep a
    have :=s.right
    have :=transfer4 (r:=r) (R:=R) (x:=x) (by have :=s.hr;omega) b h0 (by omega)
    rw [show h-(p+q+w-27+M)=h-(p+q+w-27)-M by omega];omega

theorem smallerPay (h0 : 0≤h) (t : h≤k) : pay r A h≤pay r A k := by
  unfold pay fee;omega

theorem tailBound (s : Step r L x y z R p q w) (a : L≤x)
    (b : 0≤h) (v : p+q+w-27+h≤0) (g : root r x L 0) : root r R z h := by
  have :=(nextRoot s a (by omega : (0:Int)≤0) (by omega) g).1
  have :=smallerPay (r:=r) (A:=R) b (show h≤0-(p+q+w-27) by omega)
  unfold root credit at *;omega
end E612.Sea
