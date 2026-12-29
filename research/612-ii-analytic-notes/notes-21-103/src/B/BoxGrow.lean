import BoxForms
namespace E612.Boxes
open HalfCore
set_option maxHeartbeats 3800000
set_option linter.unusedVariables false
variable {r d x y z p q w k m t l j u v a b c : Int} {n : Nat}

variable {X Y Z P Q W D : Int}

theorem dominate (e : Forms r x y z p q w m)
    (hx : x≤X) (hy : y≤Y) (hz : z≤Z) (hp : p≤P) (hw : w≤W)
    (hq : q+(X-x)+(Y-y)+(Z-z)≤Q) : Forms r X Y Z P Q W m := by
  have a := Int.mul_nonneg (show 0≤m-1 by have := e.pos;omega) (show 0≤Q-q by omega)
  have b := Int.mul_nonneg (show 0≤2*r-m by have := e.cap;omega) (show 0≤P-p by omega)
  have c := Int.mul_nonneg (show 0≤2*r-m by have := e.cap;omega) (show 0≤W-w by omega)
  obtain ⟨i,j,k,l,s,o⟩ := e
  constructor <;> grind

theorem scale (e : Forms r x y z p q w m) (h : 0<j) :
    Forms r (j*x) (j*y) (j*z) (j*p) (j*q) (j*w) m := by
  have a := Int.mul_le_mul_of_nonneg_left e.base (show 0≤j by omega)
  have b := Int.mul_le_mul_of_nonneg_left e.left (show 0≤j by omega)
  have c := Int.mul_le_mul_of_nonneg_left e.right (show 0≤j by omega)
  have f := Int.mul_le_mul_of_nonneg_left e.both (show 0≤j by omega)
  have := e.pos; have := e.cap
  constructor <;> grind

theorem addForms (e : Forms r x y z p q w m) (f : Forms r X Y Z P Q W m) :
    Forms r (x+X) (y+Y) (z+Z) (p+P) (q+Q) (w+W) m := by
  rcases e with ⟨i,j,k,l,s,o⟩
  rcases f with ⟨_,_,i',j',k',l'⟩
  constructor <;> grind

variable {f g F G : HalfCore.Seq}

def sums (d : Int) (f g : HalfCore.Seq) : Prop :=
  ∀ i, f i+f (i+1)+f (i+2)=d+g (i+1)

structure Good (r d : Int) (n : Nat) (f g : HalfCore.Seq) : Prop where
  hn : 0<n
  pf : per n f
  pg : per n g
  hf : ∀ i, 0<f i
  hg : ∀ i, 0<g i
  tr : sums d f g
  cc : Checks r f g

theorem leftIndex (hn : 0<n) (e : sums d f g) (pf : per n f) (pg : per n g) (i : Nat) :
    f (i+n-1)+f i+f (i+1)=d+g i := by
  have s := e (i+n-1)
  rw [show i+n-1+1=i+n by omega,show i+n-1+2=i+1+n by omega,pf i,pf (i+1),pg i] at s
  exact s

def rise (n : Nat) (D : Int) (F : HalfCore.Seq) : HalfCore.Seq :=
  fun i => F (i+n-1)+F i+F (i+1)-D

theorem same (h : Good r d n f g) (i : Nat) : rise n d f i = g i := by
  unfold rise;rw [leftIndex h.hn h.tr h.pf h.pg];omega

theorem create (hn : 0<n) (pf : per n f) (d : Int) :
    per n (rise n d f) ∧ sums d f (rise n d f) := by
  constructor
  · intro i; unfold rise
    rw [show i+n+n-1=i+n-1+n by omega,show i+n+1=i+1+n by omega,pf _,pf _,pf _]
  intro i; unfold rise
  rw [show i+1+n-1=i+n by omega,pf i,show i+1+1=i+2 by omega];omega

theorem greater (h : Good r d n f g) (pF : per n F) (hF : ∀ i, f i≤F i) (hd : D≤d) :
    Good r D n F (rise n D F) := by
  obtain ⟨pG,e⟩ := create h.hn pF D
  have dlt (i : Nat) : g i≤rise n D F i := by
    rw [←same h];unfold rise
    have := hF i;have := hF (i+n-1);have := hF (i+1);omega
  have m (i : Nat) : 0<F i := Int.lt_of_lt_of_le (h.hf i) (hF i)
  have a (i : Nat) : 0<rise n D F i := Int.lt_of_lt_of_le (h.hg i) (dlt i)
  refine ⟨h.hn,pF,pG,m,a,e,(exactRelax h.hn pF pG m a).mpr ?_⟩
  intro i
  obtain ⟨k,b⟩ := (exactRelax h.hn h.pf h.pg h.hf h.hg).mp h.cc i
  have := h.tr i;have := e i
  exact ⟨k,dominate b (hF i) (hF _) (hF _) (dlt i) (dlt _) (by omega)⟩

theorem dilation (h : Good r d n f g) (hj : 1≤j) :
    Good r (j*d) n (fun i => j*f i) (fun i => j*g i) := by
  have a : per n (fun i => j*f i) := by intro i; exact congrArg (fun x => j*x) (h.pf i)
  have b : per n (fun i => j*g i) := by intro i; exact congrArg (fun x => j*x) (h.pg i)
  have c (i : Nat) := Int.mul_pos hj (h.hf i)
  have v (i : Nat) := Int.mul_pos hj (h.hg i)
  refine ⟨h.hn,a,b,c,v,?_,(exactRelax h.hn a b c v).mpr ?_⟩
  · intro i
    have := congrArg (fun x=>j*x) (h.tr i)
    grind
  intro i
  obtain ⟨k,e⟩ := (exactRelax h.hn h.pf h.pg h.hf h.hg).mp h.cc i
  exact ⟨k,scale e hj⟩
end E612.Boxes
