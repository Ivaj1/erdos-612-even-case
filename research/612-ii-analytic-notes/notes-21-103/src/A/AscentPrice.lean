import AscentSteps
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

def tail (b D : Int) := max 0 (2*D-b)-max 0 (-2*D-b)
def price (r D : Int) := 140*D+21*tail (3*r) D+13*tail (8*r) D
variable {b : Int}
theorem slope (h : 0≤b) (l : y≤x) :
    0≤tail b x-tail b y ∧ tail b x-tail b y≤2*(x-y) := by
  unfold tail;omega

theorem rule (v : Pair r y p q w) (a : 120*r+8<13*y) (k : 234≤5*(p+w)+16*q)
    (lo : L≤27*r-11+p-y) (hi : -R≤27*r-11+w-y) (t : L-R=2*q-p-w) :
    price r L-price r R≤728*(q-9) := by
  have hp:=v.hp;have hw:=v.hw;have hr:=v.hr
  unfold price
  by_cases z : L≤R
  · have :=slope (b:=3*r) (by omega) z
    have :=slope (b:=8*r) (by omega) z
    omega
  have :=slope (b:=3*r) (by omega) (show R≤L by omega)
  have :=slope (b:=8*r) (by omega) (show R≤L by omega)
  by_cases d : 63≤2*(p+w)+3*q
  · omega
  have q0 : 14≤q := by
    by_cases c : q≤13
    · exact False.elim (d (priceSmall v a c))
    omega
  have g : 23*r<y := by
    by_cases c : y≤23*r
    · exact False.elim (d (far v q0 c))
    omega
  have h : tail (8*r) L=0 ∧ tail (8*r) R=0 := by unfold tail;omega
  by_cases c : 36≤p+w+2*q
  · omega
  have f : 51*r<2*y := by
    by_cases e : 2*y≤51*r
    · exact False.elim (c (way v q0 e))
    omega
  have u : tail (3*r) L=0 ∧ tail (3*r) R=0 := by unfold tail;omega
  omega

def net (r : Int) (a : HalfCore.Seq) (i n : Nat) :=
  728*Excursion.E r a i n-price r (D a i)+price r (D a (i+n))
theorem joinNet (r : Int) (a : HalfCore.Seq) (i k n : Nat) :
    net r a i (k+n)=net r a i k+net r a (i+k) n := by
  unfold net Excursion.E
  rw [join,show i+1+k=i+k+1 by omega,show i+(k+n)=i+k+n by omega,
      show ((k+n:Nat):Int)=(k:Int)+(n:Int) by omega]
  grind

theorem offset (s : Word r a u) (h : 120*r+8<13*a (i+2)) :
    0≤net r a i 3 := by
  have e:=s.triple i;have f:=s.triple (i+2);have m:=s.triple (i+1)
  have v:=Ledger.pair s (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at f m v
  have q:=threshold s.hr (s.hu i) (s.hu (i+1)) (s.hu (i+2)) (s.ha _) (s.ha _) m (Ledger.pair s i) (by grind) h
  have :=s.ha i;have :=s.ha (i+4)
  have u0:=rule (L:=D a i) (R:=D a (i+3)) (atWord s i) h q
    (by unfold D;omega) (by simp only [D,Nat.add_assoc,Nat.reduceAdd];omega) (by simp only [D,Nat.add_assoc,Nat.reduceAdd];omega)
  simp only [net,Excursion.E,total,Nat.add_assoc,Nat.reduceAdd] at *
  grind
theorem through (s : Word r a u) (g : ∀ l, l<k → 120*r+8<13*a (i+3*l+2)) :
    0≤net r a i (3*k) := by
  induction k with
  | zero => simp [net,Excursion.E,total];omega
  | succ k ih =>
    rw [Nat.mul_succ,joinNet]
    have :=ih (fun l h=>g l (by omega))
    have :=offset s (g k (by omega));omega
end E612.Ascent
