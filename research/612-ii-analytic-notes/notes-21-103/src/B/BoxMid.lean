import BoxShape
namespace E612.Boxes
open HalfCore
set_option maxHeartbeats 3800000
set_option linter.unusedVariables false
variable {r d x y z p q w k m t l j u v a b c : Int} {n : Nat}

variable {R S X Y Z x' y' z' : Int}

def tight (l c a : Int) : Prop := 0≤l*c-2*a ∧ l*c-2*a<c

theorem belowHalf (h : l=2*k+1) (s : 2*a≤l*c) :
    k*c<a ↔ tight l c a := by
  unfold tight;rw [h] at *;grind

theorem tightSlope (h : l=2*k+1) (s : tight l c a) : 2≤c := by
  unfold tight at s
  rw [h] at s
  have := show (2*k+1)*c=2*(k*c)+c by grind
  omega

def caught (t x y z p q w l : Int) : Prop :=
  tight l (t+q) y ∨ tight l (q-p) (y+x) ∨ tight l (q-w) (y+z) ∨
    tight l (q-p-w-t) (y+x+z)

def against (t x y z p q w l : Int) : Prop :=
  tight (-l) (-(t+q)) y ∨ tight (-l) (p-q) (y+x) ∨ tight (-l) (w-q) (y+z) ∨
    tight (-l) (p+w+t-q) (y+x+z)

def fork (t x y z p q w l : Int) : Prop :=
  l%2=1 ∧ caught t x y z p q w l ∧ against t x y z p q w l

theorem middle (e : Local R t X Y Z p q w j) (f : Local S t x' y' z' p q w k)
    (hr : R+S=2*r) (hx : X+x'=2*x) (hy : Y+y'=2*y) (hz : Z+z'=2*z) :
    (¬∃ m, Local r t x y z p q w m) ↔ fork t x y z p q w (j+k) := by
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := e
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := f
  let b := (j+k)/2
  have i : j+k=2*b ∨ j+k=2*b+1 := by unfold b;omega
  rcases i with a|a
  · have i0 := congrArg (fun u => u*(t+q)) a
    have i1 := congrArg (fun u => u*(q-p)) a
    have i2 := congrArg (fun u => u*(q-w)) a
    have i3 := congrArg (fun u => u*(q-p-w-t)) a
    have h : Local r t x y z p q w b := by constructor <;> grind
    unfold fork;constructor
    · intro z;exact False.elim (z ⟨b,h⟩)
    intro w;omega
  have v : 1-r≤b ∧ b+1≤r := by omega
  have lo : (¬Local r t x y z p q w b) ↔ caught t x y z p q w (j+k) := by
    have v1 := belowHalf a (show 2*y≤(j+k)*(t+q) by grind)
    have v2 := belowHalf a (show 2*(y+x)≤(j+k)*(q-p) by grind)
    have v3 := belowHalf a (show 2*(y+z)≤(j+k)*(q-w) by grind)
    have v4 := belowHalf a (show 2*(y+x+z)≤(j+k)*(q-p-w-t) by grind)
    unfold caught
    rw [←v1,←v2,←v3,←v4]
    constructor
    · intro n;by_cases o : b*(t+q)<y ∨ b*(q-p)<y+x ∨ b*(q-w)<y+z ∨ b*(q-p-w-t)<y+x+z
      · exact o
      exact False.elim (n (by constructor <;> omega))
    rintro o ⟨_,_,_,_,_,_⟩;omega
  have hi : (¬Local r t x y z p q w (b+1)) ↔ against t x y z p q w (j+k) := by
    have p0 : -(j+k)=2*(-(b+1))+1 := by omega
    have v1 := belowHalf p0 (show 2*y≤-(j+k)*(-(t+q)) by grind)
    have v2 := belowHalf p0 (show 2*(y+x)≤-(j+k)*(p-q) by grind)
    have v3 := belowHalf p0 (show 2*(y+z)≤-(j+k)*(w-q) by grind)
    have v4 := belowHalf p0 (show 2*(y+x+z)≤-(j+k)*(p+w+t-q) by grind)
    unfold against
    rw [←v1,←v2,←v3,←v4]
    constructor
    · intro n
      by_cases o : Local r t x y z p q w (b+1)
      · contradiction
      by_cases i : (b+1)*(t+q)<y ∨ (b+1)*(q-p)<y+x ∨ (b+1)*(q-w)<y+z ∨
        (b+1)*(q-p-w-t)<y+x+z
      · grind
      exact False.elim (n (by constructor <;> omega))
    rintro o ⟨_,_,_,_,_,_⟩;grind
  unfold fork
  rw [←lo,←hi]
  constructor
  · intro n; exact ⟨by omega,fun v=>n ⟨_,v⟩,fun v=>n ⟨_,v⟩⟩
  rintro ⟨_,l,u⟩ ⟨m,em⟩
  rcases em with ⟨l0,l1,u0,u1,u2,u3⟩
  have inter {w0 c0 : Int} (g : w0≤m*c0) (h : 2*w0≤(j+k)*c0) :
      (m≤b → w0≤b*c0) ∧ (b+1≤m → w0≤(b+1)*c0) := by
    by_cases d : 0≤c0
    · constructor
      · intro w;have := Int.mul_le_mul_of_nonneg_right w d;omega
      have := Int.mul_le_mul_of_nonneg_right (show j+k≤2*(b+1) by omega) d
      grind
    constructor
    · have := Int.mul_le_mul_of_nonneg_right (show 2*b≤j+k by omega) (show 0≤-c0 by omega)
      grind
    intro w;have := Int.mul_le_mul_of_nonneg_right w (show 0≤-c0 by omega);grind
  have c0 := inter u0 (by grind)
  have c1 := inter u1 (by grind)
  have c2 := inter u2 (by grind)
  have c3 := inter u3 (by grind)
  by_cases d : m≤b
  · exact l (by constructor <;> grind)
  exact u (by constructor <;> grind)
end E612.Boxes
