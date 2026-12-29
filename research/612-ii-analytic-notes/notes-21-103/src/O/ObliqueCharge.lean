import ObliqueLink
namespace E612.Oblique
open Large Pairing Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

variable {P : Int → Int}
def spread (P : Int → Int) (d : Int) := P d-P (-d)
theorem start (hr : 120≤r) (g : permitted r P) :
    spread P 14≤6 := by
  have t : Axis r 14 1 15 := by constructor <;> omega
  have f:=g _ _ _ (axis t).1
  unfold spread;exact f

theorem single (g : permitted r P) (h : Axis r d p q) :
    spread P d≤spread P (d-(2*q-p-1))+2*(q-9) := by
  obtain ⟨l,w⟩:=axis h
  have :=g _ _ _ l
  have :=g _ _ _ w
  unfold spread
  rw [show -(d-(2*q-p-1))=2*q-p-1-d by omega]
  omega

theorem repeatStep (g : permitted r P) (hp : 0<h)
    (test : ∀ j, b+h≤j → j≤d → spread P j≤spread P (j-h)+c)
    (l : 0≤x) (w : d=b+h*x) : spread P d≤spread P b+c*x := by
  suffices ∀ n : Nat, b+h*(n:Int)≤d → spread P (b+h*n)≤spread P b+c*n by
    have :=this x.toNat (by rw [Int.toNat_of_nonneg l];omega)
    rw [Int.toNat_of_nonneg l,←w] at this;exact this
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one,Int.mul_add,Int.mul_one]
    intro e
    have :=ih (by omega)
    have :=Int.mul_nonneg (show 0≤h by omega) (show 0≤(n:Int) by omega)
    have a1:=test _ (by omega) e
    rw [show b+(h*(n:Int)+h)-h=b+h*n by omega] at a1
    omega

theorem reach (h : 0<t) (l : 0<q) (a : q*b≤y) :
    ∃ d x : Int, 0≤x ∧ d=b+t*x ∧ q*d≤y ∧ y<q*(d+t) := by
  have k : 0<q*t := Int.mul_pos l h
  let X:=(y-q*b)/(q*t)
  have f : 0≤X :=Int.ediv_nonneg (by omega) (by omega)
  have u:=Int.emod_add_ediv_mul (y-q*b) (q*t)
  have v:=Int.emod_nonneg (y-q*b) (show q*t≠0 by omega)
  have w:=Int.emod_lt_of_pos (y-q*b) k
  refine ⟨b+t*X,X,f,rfl,?_,?_⟩ <;> unfold X <;> grind
end E612.Oblique
