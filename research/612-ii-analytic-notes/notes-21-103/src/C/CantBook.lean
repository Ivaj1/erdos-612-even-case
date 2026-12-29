import CantRange
namespace E612.Cant
open Large Pairing Oblique Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

variable {P : Price} {v M : Int}

def book (P : Price) (x : Int) := 3*H P 1 x-12000*x
theorem credit (pay : viable r P) (a1 : quiet r P) (row : Row r b d h p q)
    (e : x≤d) (lo : b≤x-h*n) (le : 144*(n:Int)≤r) :
    book P x≤book P (x-h*n)+6000000*(q-9)*n+1000*r ∧
    (r≤216*(n:Int) → book P x≤book P (x-h*n)+6000000*(q-9)*n) := by
  have t:=batchCost pay a1 row e lo le
  have :=Int.mul_le_mul_of_nonneg_right row.large (show (0:Int)≤n by omega)
  unfold book;omega

theorem series (pay : viable r P) (a1 : quiet r P) (row : Row r b d h p q)
    (e : b+h*(n:Int)≤d) :
    book P (b+h*n)≤book P b+6000000*(q-9)*n+1000*r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : 144*(n:Int)≤r
    · have u:=credit pay a1 row e (by omega : b≤b+h*(n:Int)-h*n) c
      rw [show b+h*(n:Int)-h*n=b by omega] at u;exact u.1
    let m:=(r/144).toNat
    have :=row.hr
    have l : 0<m ∧ m<n ∧ 144*(m:Int)≤r ∧ r≤216*(m:Int) := by unfold m;omega
    have g:=Int.mul_le_mul_of_nonneg_left (show (m:Int)≤n by omega) (show 0≤h by have :=row.large;omega)
    have t:=credit pay a1 row e (n:=m) (by omega) l.2.2.1
    have k:=t.2 l.2.2.2
    have y : ((n-m:Nat):Int)=(n:Int)-m := by omega
    have v : h*((n-m:Nat):Int)=h*n-h*m := by rw [y,Int.mul_sub]
    have w:=Int.mul_nonneg (show 0≤h by have :=row.large;omega) (show (0:Int)≤m by omega)
    have z:=ih (n-m) (by omega) (by omega)
    rw [v,←Int.add_sub_assoc,y,Int.mul_sub] at z
    omega

theorem band (pay : viable r P) (a1 : quiet r P) (row : Row r b d h p q)
    (l : 0≤x) (w : d=b+h*x) :
    book P d≤book P b+6000000*(q-9)*x+1000*r := by
  have :=series pay a1 row (n:=x.toNat) (by rw [Int.toNat_of_nonneg l,←w];omega)
  rw [Int.toNat_of_nonneg l,←w] at this;exact this
end E612.Cant
