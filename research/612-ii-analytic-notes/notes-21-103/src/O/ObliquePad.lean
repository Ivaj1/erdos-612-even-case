import ObliqueWord
namespace E612.Oblique
open Large Pairing Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

def rim (r L x : Int) : Pt := ⟨L,27*r-9+L+x,1⟩
def lid (r L : Int) : Pt := ⟨2*(27*r-9),3*(27*r-9)+L,1⟩
theorem rimGood (hr : 120≤r) (g : 1≤L) (u : 1≤x) (l : L+x≤8*r+2) :
    Good r 9 (rim r L x) := by
  simp only [Good,rim,Int.one_mul,Int.sub_self,Int.zero_mul];omega
theorem lidGood (hr : 120≤r) (g : 1≤L) :
    Good r 9 (lid r L) := by
  simp only [Good,lid,Int.one_mul,Int.sub_self,Int.zero_mul];omega

theorem pad (hr : 120≤r) (a0 : 1≤L) (b0 : 1≤R)
    (l : X.a+L≤8*r+2) (f : Z.a+R≤8*r+2)
    (x0 : Good r 9 X) (z0 : Good r 9 Z) (x1 : X.k<2*r) (z1 : Z.k<2*r) :
    ∃ t, Segment r 9 Z (rim r R Z.a) (rim r L X.a) X t := by
  have g:=rimGood hr a0 x0.1 (by omega)
  have h:=rimGood hr b0 z0.1 (by omega)
  have p:=lidGood hr a0
  have q:=lidGood hr b0
  have i:=exactEdge h z0 q (by simp only [rim];omega) (by simp only [rim,lid];omega)
    (by simp only [rim,lid];omega)
  have j:=exactEdge q h p (by simp only [rim,lid];omega) (by simp only [lid];omega)
    (by simp only [rim,lid];omega)
  have k:=exactEdge p q g (by simp only [lid];omega) (by simp only [rim,lid];omega)
    (by simp only [rim,lid];omega)
  have m:=exactEdge g p x0 (by simp only [rim,lid];omega) (by simp only [rim];omega)
    (by simp only [rim,lid];omega)
  exact ⟨_,(((Segment.one i).join (.one j)).join (.one k)).join (.one m)⟩

theorem grant (hr : 120≤r) (a0 : 1≤L) (b0 : 1≤R)
    (l : X.a+L≤8*r+2) (f : Z.a+R≤8*r+2)
    (x0 : Good r 9 X) (z0 : Good r 9 Z) (x1 : X.k<2*r) (z1 : Z.k<2*r)
    (step : Segment r 9 (rim r L X.a) X Z (rim r R Z.a) s)
    (e : 3*c=s+(X.a-L)+(Z.a-R)) :
    feasible r (X.a-L) (R-Z.a) c ∧ feasible r (Z.a-R) (L-X.a) c := by
  obtain ⟨t,h⟩:=pad hr a0 b0 l f x0 z0 x1 z1
  refine ⟨embed hr step h l (by simp only [rim];omega) e, embed hr step.rev h.rev f (by simp only [rim];omega) ?_⟩
  simp only [rim];omega
end E612.Oblique
