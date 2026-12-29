import CantStrip
namespace E612.Cant
open Large Pairing Oblique Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

variable {P : Price} {v M : Int}

def quiet (r : Int) (P : Price) :=
  ∀ L d : Int, 1≤L → 144*(L-1)≤10*r → 14≤d → d+2*L≤8*r+2 →
    3*(H P L d-H P 1 d)≤1000*r

structure Row (r b d h p q : Int) : Prop where
  hr : 288≤r
  lo : 14≤b
  hi : d≤8*r
  step : h=2*q-p-1
  large : 18≤h
  gain : 2*(q-p)≤h
  pos : 1≤q-p
  bound : q-p≤10
  fit : ∀ a j : Int, b+h≤a → a≤d → 0≤j → 144*(j+1)≤r → b+h≤a-h*j →
          Fit r (1+(q-p)*j) (a-h*j) p q

theorem batch (pay : viable r P) (row : Row r b d h p q)
    (e : x≤d) (lo : b≤x-h*n) (le : 144*(n:Int)≤r) :
    H P 1 x≤H P (1+(q-p)*n) (x-h*n)+2000000*(q-9)*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one] at lo
    have :=row.large
    have :=Int.mul_nonneg (show 0≤h by omega) (show (0:Int)≤n by omega)
    have v:=ih (by omega) (by omega)
    have t:=point pay (row.fit x n (by omega) e (by omega) (by omega) (by omega))
    rw [←row.step] at t
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one,Int.mul_add,Int.mul_one,Int.mul_add,Int.mul_one]
    rw [show 1+((q-p)*(n:Int)+(q-p))=q-p+(1+(q-p)*(n:Int)) by omega,
        show x-(h*(n:Int)+h)=x-h*n-h by omega]
    omega

theorem batchCost (pay : viable r P) (a1 : quiet r P) (row : Row r b d h p q)
    (e : x≤d) (lo : b≤x-h*n) (le : 144*(n:Int)≤r) :
    3*H P 1 x≤3*H P 1 (x-h*n)+6000000*(q-9)*n+1000*r := by
  have t:=batch pay row e lo le
  have f:=row.bound;have l:=row.large;have k:=row.step;have v:=row.pos
  have m:=row.hi;have o:=row.lo
  have j:=row.gain
  have g : (q-p)*(n:Int)≤10*n := Int.mul_le_mul_of_nonneg_right f (by omega)
  have :=Int.mul_nonneg (show 0≤q-p by omega) (show (0:Int)≤n by omega)
  have :=Int.mul_le_mul_of_nonneg_right j (show (0:Int)≤n by omega)
  have z:=a1 (1+(q-p)*n) (x-h*n) (by omega) (by omega) (by omega) (by grind)
  grind
end E612.Cant
