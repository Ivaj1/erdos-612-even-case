import BoxFill
namespace E612.Boxes
open HalfCore
set_option maxHeartbeats 3800000
set_option linter.unusedVariables false
variable {r d x y z p q w k m t l j u v a b c : Int} {n : Nat}


structure Local (r t x y z p q w j : Int) : Prop where
  low : 1-r≤j
  high : j≤r
  a : y≤j*(t+q)
  b : y+x≤j*(q-p)
  c : y+z≤j*(q-w)
  d : y+x+z≤j*(q-p-w-t)

theorem center :
    Forms r (r*t+x) (r*t+y) (r*t+z) (t+p) (t+q) (t+w) (r+j) ↔
    Local r t (x-r*p) (y-r*q) (z-r*w) p q w j := by
  constructor
  · rintro ⟨a,b,c,e,f,h⟩;constructor <;> grind
  rintro ⟨a,b,c,e,f,h⟩;constructor <;> grind

theorem stable :
    Local r t x y z p q w 0 ↔ 1≤r ∧ y+max 0 x+max 0 z≤0 := by
  constructor
  · rintro ⟨a,b,c,d,e,h⟩;simp only [Int.zero_mul] at *;omega
  rintro ⟨a,b⟩;constructor <;> (try simp only [Int.zero_mul]) <;> omega

theorem window (h : Local r t x y z p q w j) :
    Local r l x y z p q w j ↔
    y-j*(t+q)≤j*(l-t) ∧ j*(l-t)≤j*(q-p-w-t)-(y+x+z) := by
  obtain ⟨i,s,a,b,c,d⟩ := h
  constructor
  · rintro ⟨_,_,a',_,_,d'⟩;constructor <;> grind
  rintro ⟨a',d'⟩;constructor <;> grind

theorem between (h : Local r t x y z p q w j) (g : Local r u x y z p q w j)
    (v0 : t≤l) (v1 : l≤u) : Local r l x y z p q w j := by
  rw [window h] at g ⊢
  by_cases a : 0≤j
  · have := Int.mul_nonneg a (show 0≤l-t by omega)
    have := Int.mul_nonneg a (show 0≤u-l by omega)
    have := h.a;grind
  have := Int.mul_nonneg (show 0≤-j by omega) (show 0≤l-t by omega)
  have := Int.mul_nonneg (show 0≤-j by omega) (show 0≤u-l by omega)
  have := h.d;grind

theorem obstruction (h : Local r t x y z p q w j) (hr : 2≤r)
    (no : ¬ ∃ k, Local r (t+1) x y z p q w k) :
    0<y+max 0 x+max 0 z ∧
    (0<j ∧ j*(q-p-w-t)-(y+x+z)<j ∨ j<0 ∧ j*(t+q)-y< -j) := by
  have a : ¬Local r (t+1) x y z p q w 0 := fun e => no ⟨0,e⟩
  have b : ¬Local r (t+1) x y z p q w j := fun e => no ⟨j,e⟩
  rw [stable] at a
  rw [window h] at b
  rw [show t+1-t=1 by omega,Int.mul_one] at b
  have := h.a; have := h.d
  omega

abbrev Vec := HalfCore.Seq
def ax (r t : Int) (f : Vec) : Vec := fun i => r*t+f i
def ex (t : Int) (g : Vec) : Vec := fun i => t+g i
def shiftBal (r : Int) (f g : Vec) : Vec := fun i => f i-r*g i
def cell (r t : Int) (f g : Vec) (i : Nat) (j : Int) :=
  Local r t (shiftBal r f g i) (shiftBal r f g (i+1)) (shiftBal r f g (i+2))
    (g i) (g (i+1)) (g (i+2)) j

def RangeOK (r t : Int) (f g : Vec) : Prop :=
  (∀ i, 1≤r*t+f i ∧ r*t+f i≤2*(t*(3*r-1))) ∧ (∀ i, 1≤t+g i)

structure Pattern (n : Nat) (f g : Vec) : Prop where
  hn : 0<n
  pf : per n f
  pg : per n g
  tr : ∀ i, f i+f (i+1)+f (i+2)=g (i+1)
  unit : total f 0 n= -1

def enabled (r t : Int) (f g : Vec) := RangeOK r t f g ∧ ∀ i, ∃ j, cell r t f g i j

variable {f g : Vec}

theorem four : Relax r (ax r t f) (ex t g) ↔ ∀ i, ∃ j, cell r t f g i j := by
  constructor
  · intro h i
    obtain ⟨m,e⟩ := h i
    refine ⟨m-r,?_⟩
    unfold cell shiftBal
    rw [←center,show r+(m-r)=m by omega]
    exact e
  intro h i
  obtain ⟨j,e⟩ := h i
  exact ⟨r+j,center.mpr e⟩
end E612.Boxes
