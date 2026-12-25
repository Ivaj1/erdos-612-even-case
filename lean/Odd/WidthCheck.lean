import Odd.Contacts
import Odd.Ribbon

/-! Check one period from widths alone. No supplied excesses, clique
sizes, colours, degree assertions or auxiliary optimality conditions. -/
namespace E612.Odd.Scalar
open Finset
variable {r t d n b z k : ℕ}

def unpack (b n z i : ℕ) := (z >>> (b*(i%n)))%(2^b)

theorem periodic (b n z : ℕ) : Function.Periodic (unpack b n z) n := by
  intro i;simp [unpack]

def checkAt (k d n : ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  let u := excess d n a
  let m := (a (i+1)-1)/u (i+1)+1
  Nat.ble 1 (a i) && Nat.ble 1 (u i) && Nat.ble m k &&
    Nat.ble (a (i+1)+(a i-(k-m)*u i)+(a (i+2)-(k-m)*u (i+2))) (m*u (i+1))

def check (r t b n z : ℕ) :=
  let a := unpack b n z
  Nat.ble 1 n && Ribbon.all (checkAt (2*r) (t*(3*r-1)) n a) n &&
    Nat.ble (Ribbon.total a n+1) (r*t*n)

theorem all_iff {f : ℕ → Bool} :
    Ribbon.all f n = true ↔ ∀ i < n, f i = true := by
  constructor
  · exact fun h _ hi => Ribbon.good_at h hi
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro h
    simp only [Ribbon.all,Bool.and_eq_true]
    exact ⟨h n (by omega),ih fun i hi => h i (by omega)⟩

theorem check_iff : check r t b n z = true ↔
    Word (2*r) (t*(3*r-1)) n (unpack b n z) (excess (t*(3*r-1)) n (unpack b n z)) ∧
    failed r t n (unpack b n z) := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq,Ribbon.sum_total,all_iff]
  by_cases hn : 0 < n
  · rw [← list_iff hn (periodic b n z)]
    simp only [checkAt,Bool.and_eq_true,Nat.ble_eq,listOK,contact,
      failed,show 1 ≤ n from hn,true_and,and_assoc]
    rfl
  exact iff_of_false (fun h => hn h.1.1) (fun h => hn h.1.pos)

theorem certificate (hr : 2 ≤ r) (ht : 0 < t) (ok : check r t b n z = true) :
    ¬Claim r (t*(3*r-1)) :=
  (check_iff.mp ok).1.refute hr ht rfl (check_iff.mp ok).2

end E612.Odd.Scalar
