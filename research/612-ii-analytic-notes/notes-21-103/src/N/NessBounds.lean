import NessMix
namespace E612.Ness
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Crag Hill Bank Spire
open Burr (Ht Loc Face Aux facesFit Last conic)
open Burr (Finish coords coordsD coordsH coordsZ relabel level)

theorem limits (Q : Rule r b θ) (u : 0≤d) (v : x≤8500*r) (a : d≤x) :
    -11000*(x-d)≤Q.fee x-Q.fee d ∧ Q.fee x-Q.fee d≤4000*(x-d) ∧
    0≤Q.mass x-Q.mass d ∧ Q.mass x-Q.mass d≤16000*(x-d) := by
  have g (i : Int) (m : d≤i) (n : i<x) :
      -11000≤Q.fee (i+1)-Q.fee i ∧ Q.fee (i+1)-Q.fee i≤4000 ∧
      0≤Q.mass (i+1)-Q.mass i ∧ Q.mass (i+1)-Q.mass i≤16000 := by
    obtain ⟨j,l,k,h,_⟩:=Q.unit i (by omega) (by omega)
    exact ⟨j,by unfold grade diff at l;omega,k,h⟩
  have :=Burr.cumulative Q.fee (s:=1) (t:=4000) a (by intro i m n;have :=g i m n;omega)
  have :=Burr.cumulative Q.fee (s:= -1) (t:=11000) a (by intro i m n;have :=g i m n;omega)
  have :=Burr.cumulative Q.mass (s:=1) (t:=16000) a (by intro i m n;have :=g i m n;omega)
  have :=Burr.cumulative Q.mass (s:= -1) (t:=0) a (by intro i m n;have :=g i m n;omega)
  omega

theorem bendFee (Q : Rule r b θ) (l : Floor r b x h) (g : Floor r b d z)
    (s : d≤x) (w : 50*(x-d)≤1350*r)
    (t : 11*h≤37*x-54000*r ∨ 11*z≤37*d-54000*r) :
    Q.fee x≤Q.fee d := by
  have c:=Burr.cumulative Q.fee (s:=1) (t:=0) s (by
    intro i m n
    have :=(Q.unit i (by have :=g.1;omega) (by have :=l.2.1;omega)).2.2.2.2.2 (by
      unfold bend;unfold Floor at *;omega)
    unfold diff at this;omega)
  omega

theorem realize (j : suit p q w) (c : Cut r b x y)
    (s : Face r x y p q w ∧ Aux r x y p q w) : Fit r b x y p q w :=
  ⟨c,j.1,j.2.1,j.2.2.1,j.2.2.2.1,j.2.2.2.2.1,j.2.2.2.2.2.1,s.1.1,s.2.1,
     fun h => ⟨s.1.2 h,s.2.2 h⟩⟩



theorem valid (hr : 2000≤r) (g : 1≤u) (c : Shift (2945*u*r) b)
    (l : adjust r x L=0) (s : Zone r b u x L) (d0 : Crag.band r x L) (j : suit p q w)
    (a : Crag.side r x L p q w) (e : Crag.side r L x w q p) (h : 1≤L) :
    Fit (2945*u*r) b (Loc u x L) (1000*(2945*u)*L) p q w := by
  unfold Zone at s
  rw [level l] at s
  have f:=facesFit j a e (by omega) (show 0≤2945*u by omega)
  rw [show 1000*(2945*u)*(x-L)=Loc u x L by unfold Loc;grind] at f
  exact realize j ⟨c,s,Int.mul_nonneg (by omega) (by omega)⟩ f



def Duty (θ u v : Int) := -(1000000*θ*2945*u*v)
theorem more (g : 1≤u) (Q : Rule (2945*u*r) b θ) (t : 0≤m) :
    Duty θ u m≤ -(1000000*37*2945*u*m) := by
  have :=Int.mul_nonneg (show 0≤u by omega) t
  unfold Duty
  rcases Q.rate with ⟨rfl,_⟩|⟨rfl,_⟩ <;>grind
end E612.Ness
