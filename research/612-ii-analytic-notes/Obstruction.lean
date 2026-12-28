import Std
/-!
Finite obstructions to the sufficiency of the second note's uniform reserve.
Contacts include every cyclic join. Cost is multiplied by r, and room by 2.
These words have positive surplus.
-/
namespace E612.Obstruction
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def d (r : Nat) := 27*r-9
abbrev Word := Array Nat
def a (s : Word) (i : Nat) := s[i%s.size]?.getD 0
def u (r : Nat) (s : Word) (i : Nat) :=
  a s (i+(s.size-1))+a s i+a s (i+1)-d r
def check (r : Nat) (s : Word) (i : Nat) : Bool :=
  let m := (a s i-1)/u r s i + 1
  let j := i+(s.size-1)
  decide (0<a s i ∧ a s i≤2*d r ∧ 0<u r s i ∧ m≤2*r ∧
    a s i + (a s j-(2*r-m)*u r s j) + (a s (i+1)-(2*r-m)*u r s (i+1)) ≤ m*u r s i)

def valid (r : Nat) (s : Word) : Bool :=
  decide (0<s.size) && (List.range s.size).all (check r s)

def ell2 (r A B : Nat) : Int :=
  min (2*(14*(r:Int)-9-A-B))
    (min (27*(r:Int)-9-2*A-B) (27*(r:Int)-9-A-2*B))
def mark (r : Nat) (s : Word) (i : Nat) : Bool :=
  decide (0<ell2 r (a s (i+1)) (a s i))
def weight (r : Nat) (s : Word) (i : Nat) : Int :=
  (r:Int)*((u r s (i+1):Int)+u r s (i+2)+u r s (i+3)-27)+9-u r s (i+2)
def bound (r : Nat) (s : Word) (i : Nat) : Int :=
  (r:Int)*max 0 (ell2 r (a s (i+1)) (a s i)-30)
def trail (r : Nat) (s : Word) (i : Nat) : Nat → Bool
  | 0 => mark r s i
  | n+1 => mark r s i && trail r s (i+3) n
def bill (r : Nat) (s : Word) (i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => weight r s i + bill r s (i+3) n

-- Allow the price to depend even on the position within this particular word.
structure Fits (r : Nat) (s : Word) (f : Nat → Rat) : Prop where
  size : ∀ i, mark r s i = true →
    -((bound r s i):Rat) ≤ f i ∧ f i ≤ (bound r s i : Rat)
  move : ∀ i, mark r s i = true → mark r s (i+3) = true →
    f (i+3)-f i ≤ 12*(weight r s i : Rat)

theorem first {r i n : Nat} {s : Word} (t : trail r s i n = true) :
    mark r s i = true := by
  cases n <;> simp [trail] at t <;> grind

theorem telescope {r i n : Nat} {s : Word} {f : Nat → Rat}
    (p : Fits r s f) (t : trail r s i n = true) :
    f (i+3*n)-f i ≤ 12*(bill r s i n : Rat) ∧ mark r s (i+3*n) = true := by
  induction n generalizing i with
  | zero =>
    simp [trail] at t
    simp [bill,t]
    grind
  | succ n ih =>
    simp only [trail,Bool.and_eq_true] at t
    have := p.move i t.1 (first t.2)
    have a := ih t.2
    rw [show i+3*(n+1)=i+3+3*n by omega,bill]
    grind

theorem fail {r i n : Nat} {s : Word}
    (t : trail r s i n = true)
    (bad : bound r s i+bound r s (i+3*n)+12*bill r s i n < 0) :
    ¬ ∃ f, Fits r s f := by
  rintro ⟨f,p⟩
  obtain ⟨c,e⟩ := telescope p t
  have := p.size i (first t)
  have := p.size (i+3*n) e
  have := Rat.intCast_lt_intCast.mpr bad
  grind


def word17 : Word := #[8,221,237,4,210,249,5,197,263,3,185,277,1,173,289,2,160,301,3,147,313,4,134,323,8,120,334,10,107,343,15,94,349,23,80,355,30,68,359,38,57,361,47,47,361,57,38,359,68,30,355,80,23,349,94,15,343,107,10,334,120,8,323,134,4,313,147,3,301,160,2,289,173,1,277,185,3,263,197,5,249,210,4,237,221,8,900]
theorem real17 :
    valid 17 word17 = true ∧ word17.toList.sum = 9*17*word17.size+603 ∧
    mark 17 word17 0 = false ∧ mark 17 word17 (6+3*26) = false ∧
    trail 17 word17 3 26 = true ∧ bill 17 word17 3 26 = -4 ∧
    bound 17 word17 3+bound 17 word17 (3+3*26)+12*bill 17 word17 3 26 = -48 := by
  decide +kernel

theorem no17 : ¬ ∃ f, Fits 17 word17 f := by
  obtain ⟨_,_,_,_,t,_,b⟩ := real17
  exact fail t (by rw [b]; decide)


def word20 : Word := #[14,257,282,3,247,294,4,234,308,2,222,320,3,209,332,4,196,344,5,183,356,6,170,366,10,156,377,12,143,385,19,129,394,22,117,400,30,103,406,37,91,410,46,79,412,56,67,413,67,56,412,79,46,410,91,37,406,103,30,400,117,22,394,129,19,385,143,12,377,156,10,366,170,6,356,183,5,344,196,4,332,209,3,320,222,2,308,234,4,294,247,3,282,257,14,1062]
theorem real20 :
    valid 20 word20 = true ∧ word20.toList.sum = 9*20*word20.size+719 ∧
    mark 20 word20 0 = false ∧ mark 20 word20 (6+3*29) = false ∧
    trail 20 word20 3 29 = true ∧ bill 20 word20 3 29 = -25 ∧
    bound 20 word20 3+bound 20 word20 (3+3*29)+12*bill 20 word20 3 29 = -140 := by
  decide +kernel

theorem no20 : ¬ ∃ f, Fits 20 word20 f := by
  obtain ⟨_,_,_,_,t,_,b⟩ := real20
  exact fail t (by rw [b]; decide)

end E612.Obstruction

