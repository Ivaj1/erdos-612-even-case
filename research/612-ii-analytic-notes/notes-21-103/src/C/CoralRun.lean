import CoralFold
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

def strip (r x L p q w n : Int) :=
  0≤n ∧ L+n*(q-p)≤x-n*(q-w) ∧
  ∀ i : Int, 0≤i → i<n →
    let X:=x-i*(q-w)
    let B:=L+i*(q-p)
    let Z:=B+(q-p)
    B≤X ∧ Window r B X (27*r-9+q-X-Z) Z (X-(q-w)) p q w

theorem travel (s : strip r x L p q w n) :
    Road r upper x L (x-n*(q-w)) (L+n*(q-p)) (n*(p+q+w-27)) (n*max 0 (27-p-q-w)) := by
  obtain ⟨pn,d,v⟩:=s
  have aux (k : Nat) (i : Int) (z : 0≤i) (e : i+k=n) :
      Road r upper (x-i*(q-w)) (L+i*(q-p)) (x-n*(q-w)) (L+n*(q-p))
        ((k:Int)*(p+q+w-27)) ((k:Int)*max 0 (27-p-q-w)) := by
    induction k generalizing i with
    | zero =>
      rw [show i=n by omega]
      simpa using (Road.stop (P:=upper) (r:=r) d)
    | succ k ih =>
      have h:=v i z (by omega)
      have t:=ih (i+1) (by omega) (by omega)
      rw [Int.add_mul,Int.add_mul (a:=i),Int.one_mul,Int.one_mul,←Int.sub_sub,←Int.add_assoc] at t
      have g:=Road.move (P:=upper) h.1 h.2 t
      apply eqRoad g <;> grind
  have v0:=aux n.toNat 0 (by omega) (by omega)
  simpa only [Int.zero_mul,Int.add_zero,Int.sub_zero,Int.toNat_of_nonneg pn] using v0

def guards (k e : Int) := 20≤k ∧ 0≤e ∧ e≤2*k
end E612.Coral
