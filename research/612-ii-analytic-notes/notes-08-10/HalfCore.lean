import Std
/-! Adapted from the sixth note by Ivaj. These are the parts of the
alternating-chain, flow and denominator arguments needed below.
There is no degree bound on Chain, Line or Scalar in this version. -/
namespace E612.HalfCore
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
variable {r d a b c x y z : Int}

theorem across {A B X Y Z : Int} (eqA : X+A+Y=d+a) (eqY : A+Y+B=d+y)
    (eqB : Y+B+Z=d+b) (l : X<r*x) (p : r*a<A) (q : r*b<B) (t : Z<r*z) :
    r*(a-z)≤y-b-2 ∧ r*(b-x)≤y-a-2 := by
  rw [Int.mul_sub,Int.mul_sub]
  omega

abbrev Seq := Nat → Int
variable {H L A X : Seq} {k i n : Nat}
structure Chain (r d : Int) (H L A X : Seq) (k : Nat) : Prop where
  rank : 2≤r
  hi : ∀ j, j<k → 1≤H j
  lo : ∀ j, j≤k → 1≤L j
  pos : ∀ j, j<k → r*H j<A j
  neg : ∀ j, j≤k → X j<r*L j
  odd : ∀ j, j<k → X j+A j+X (j+1)=d+H j
  even : ∀ j, j+1<k → A j+X (j+1)+A (j+1)=d+L (j+1)

def gain (H L : Seq) (i : Nat) : Nat → Int
  | 0 => -L i
  | n+1 => H i-L i+gain H L (i+1) n
theorem back (H L : Seq) (i n : Nat) :
    gain H L i (n+1)=gain H L i n+H (i+n)-L (i+n+1) := by
  induction n generalizing i with
  | zero => simp [gain]; omega
  | succ n ih =>
    change H i-L i+gain H L (i+1) (n+1)=H i-L i+gain H L (i+1) n+H (i+(n+1))-L (i+(n+1)+1)
    rw [ih (i+1), show i+1+n=i+(n+1) by omega]
    omega

end E612.HalfCore

namespace E612.HalfCore
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {r d a b c x y z : Int}

theorem guardTwo (hr : 2≤r) (hx : 1≤x) (hb : 1≤b) (hy : 1≤y)
    (f : r*(a-z) ≤ y-b-2) (g : r*(b-x) ≤ y-a-2) (dom : x+y≤a) :
    b<x ∧ b+2≤z := by
  have bx : b<x := by
    by_cases e : x≤b
    · have := Int.mul_nonneg (show 0≤r by omega) (show 0≤b-x by omega)
      omega
    omega
  by_cases e : z≤b+1
  · have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤a-z by omega)
    grind
  omega

variable {H L A X : Seq} {k i n : Nat}
def peak (H L : Seq) (i : Nat) := L i+L (i+1)≤H i

theorem guardFront (u : Chain r d H L A X k) (len : i+2≤k) (p : peak H L i) :
    H (i+1)<L i ∧ H (i+1)+2≤L (i+2) := by
  obtain ⟨f,g⟩ := across (u.odd i (by omega)) (u.even i (by omega))
    (u.odd (i+1) (by omega)) (u.neg i (by omega)) (u.pos i (by omega))
    (u.pos (i+1) (by omega)) (u.neg (i+2) len)
  exact guardTwo u.rank (u.lo i (by omega)) (u.hi (i+1) (by omega)) (u.lo (i+1) (by omega)) f g p

theorem guardRear (u : Chain r d H L A X k) (len : i+2≤k) (p : peak H L (i+1)) :
    H i<L (i+2) ∧ H i+2≤L i := by
  obtain ⟨f,g⟩ := across (u.odd i (by omega)) (u.even i (by omega))
    (u.odd (i+1) (by omega)) (u.neg i (by omega)) (u.pos i (by omega))
    (u.pos (i+1) (by omega)) (u.neg (i+2) len)
  exact guardTwo u.rank (u.lo (i+2) len) (u.hi i (by omega)) (u.lo (i+1) (by omega)) g f
    (by unfold peak at p; simp only [Nat.add_assoc,Nat.reduceAdd] at p; omega)

theorem apart (u : Chain r d H L A X k) (len : i+2≤k) (p : peak H L i) : ¬peak H L (i+1) := by
  have := (guardFront u len p).2
  have := u.lo (i+1) (by omega)
  unfold peak
  simp only [Nat.add_assoc,Nat.reduceAdd]
  omega
end E612.HalfCore

namespace E612.HalfCore
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
open scoped Classical
variable {r d : Int} {H L A X : Seq} {k i n : Nat}

noncomputable def demand (H L : Seq) (i : Nat) := if peak H L i then (0:Int) else H i
def taken (k : Nat) (H L : Seq) (i : Nat) :=
  (0<i ∧ peak H L (i-1)) ∨ (i<k ∧ peak H L i)
noncomputable def room (k : Nat) (H L : Seq) (i : Nat) :=
  if taken k H L i then (0:Int) else L i

theorem split (H L : Seq) (i j m : Nat) :
    gain H L i (j+1+m) = gain H L i j + H (i+j) + gain H L (i+j+1) m := by
  induction j generalizing i with
  | zero =>
    rw [show 0+1+m=m+1 by omega,gain,gain]
    simp only [Nat.add_zero]
    omega
  | succ j ih =>
    rw [show j+1+1+m=j+1+m+1 by omega,gain,ih,gain,
      show i+1+j=i+(j+1) by omega]
    omega
end E612.HalfCore

namespace E612.HalfCore
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
open scoped Classical
variable {r d : Int} {H L A X D R f g : Seq} {k i n : Nat}

def carry (D R : Seq) : Nat → Int
  | 0 => 0
  | n+1 => max 0 (carry D R n+D n-R n)

theorem tight (D R : Seq) (n : Nat) :
    ∃ i m, i+m=n ∧ carry D R n - R n = gain D R i m := by
  induction n with
  | zero => exact ⟨0,0,rfl,by simp [carry,gain]⟩
  | succ n ih =>
    by_cases h : carry D R n + D n ≤ R n
    · exact ⟨n+1,0,rfl,by rw [carry,gain]; omega⟩
    obtain ⟨i,m,eq,v⟩ := ih
    refine ⟨i,m+1,by omega,?_⟩
    rw [carry,back,eq]
    omega

def wt (D g : Seq) (j : Nat) := D j*g j

noncomputable def bonus (H L g f : Seq) (i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => (if peak H L i then H i*g i-L i*f i-L (i+1)*f (i+1) else 0) +
      bonus H L g f (i+1) n

noncomputable def prev (H L f : Seq) (i : Nat) :=
  if 0<i ∧ peak H L (i-1) then L i*f i else 0

theorem exactLoss (u : Chain r d H L A X k) (g f : Seq) (len : i+n=k) :
    gain (wt H g) (wt L f) i n =
      gain (wt (demand H L) g) (wt (room k H L) f) i n +
        bonus H L g f i n - prev H L f i := by
  induction n generalizing i with
  | zero =>
    rw [gain,gain,bonus]
    unfold wt room taken prev
    have : ¬i<k := by omega
    simp [this]
    split <;> omega
  | succ n ih =>
    rw [gain,gain,bonus,ih (i:=i+1) (by omega)]
    have t : i<k := by omega
    have v : peak H L i → ¬(0<i ∧ peak H L (i-1)) := by
      rintro q ⟨a,b⟩
      have x := apart u (i:=i-1) (by omega) b
      rw [show i-1+1=i by omega] at x
      exact x q
    unfold wt room taken prev demand
    simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, true_and, t]
    by_cases q : peak H L i
    · simp [q,v q]; omega
    simp [q]
    split <;> omega
end E612.HalfCore

/-!
Cyclic application, first part. All widths are indexed by Nat, with
periodicity imposed separately. b is width minus rank times excess.
The integer g represents a common positive multiple of b/u.
-/
namespace E612.HalfCore
set_option maxHeartbeats 2100000
set_option linter.unusedVariables false
open scoped Classical

def total (v : Seq) (i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => v i + total v (i+1) n

theorem join (v : Seq) (i m n : Nat) :
    total v i (m+n)=total v i m+total v (i+m) n := by
  induction m generalizing i with
  | zero => simp [total]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega,total,ih,total,show i+1+m=i+(m+1) by omega]
    omega

structure Line (r d M : Int) (a u b g v : Seq) : Prop where
  hr : 2≤r
  hm : 0<M
  hu : ∀ i, 0<u i
  width : ∀ i, b i = a i-r*u i
  triple : ∀ i, a i+a (i+1)+a (i+2)=d+u (i+1)
  prod : ∀ i, u i*g i=M*b i
  pair : ∀ i, g i+g (i+1)≤0
  low : ∀ i, b i≤0 → v i=b i
  high : ∀ i, 0<b (i+1) → v (i+1) = b (i+1) -
    (if u i+u (i+2)≤u (i+1) then b i+b (i+1)+b (i+2) else 0)

variable {r d M : Int} {a u b g v : Seq} {i n k : Nat}
theorem sign (s : Line r d M a u b g v) (j : Nat) : 0<b j ↔ 0<g j := by
  have p := s.prod j
  constructor
  · intro h
    have := Int.mul_pos s.hm h
    by_cases w : g j≤0
    · have := Int.mul_nonneg (Int.le_of_lt (s.hu j)) (show 0≤-g j by omega)
      grind
    omega
  intro h
  have := Int.mul_pos (s.hu j) h
  by_cases w : b j≤0
  · have := Int.mul_nonneg (Int.le_of_lt s.hm) (show 0≤-b j by omega)
    grind
  omega

theorem adjacent (s : Line r d M a u b g v) (j : Nat) :
    (0<b j → b (j+1)<0) ∧ (0<b (j+1) → b j<0) := by
  have p := s.pair j
  have neg (l : Nat) (h : g l<0) : b l<0 := by
    have w := Int.mul_pos (s.hu l) (show 0< -g l by omega)
    have := s.prod l
    by_cases t : 0≤b l
    · have := Int.mul_nonneg (Int.le_of_lt s.hm) t
      grind
    omega
  constructor
  · intro h
    have := (sign s j).mp h
    exact neg _ (by omega)
  intro h
  have := (sign s (j+1)).mp h
  exact neg _ (by omega)

def evenAt (v : Seq) (i j : Nat) := v (i+2*j)
def oddAt (v : Seq) (i j : Nat) := v (i+2*j+1)
def minusAt (v : Seq) (i j : Nat) := -v (i+2*j)

theorem scaleArc (s : Line r d M a u b g v) (i j n : Nat)
    (l : ∀ t, j≤t → t≤j+n → b (i+2*t)<0)
    (p : ∀ t, j≤t → t<j+n → 0<b (i+2*t+1)) :
    M*total v (i+2*j) (2*n+1) =
    gain (wt (oddAt u i) (oddAt g i)) (wt (evenAt u i) (minusAt g i)) j n -
      bonus (oddAt u i) (evenAt u i) (oddAt g i) (minusAt g i) j n := by
  induction n generalizing j with
  | zero =>
    have q := s.low (i+2*j) (by have := l j (by omega) (by omega); omega)
    have := s.prod (i+2*j)
    simp only [total,gain,bonus,wt,evenAt,minusAt,q]
    grind
  | succ n ih =>
    have a0 := s.low (i+2*j) (by have := l j (by omega) (by omega); omega)
    have a1 := s.high (i+2*j) (p j (by omega) (by omega))
    have t := ih (j+1) (by intros h x y; exact l h (by omega) (by omega))
      (by intros h x y; exact p h (by omega) (by omega))
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,total,total,
      show i+2*j+1+1=i+2*(j+1) by omega,Int.mul_add, Int.mul_add,t,gain,bonus,a0,a1]
    have v0 := s.prod (i+2*j)
    have v1 := s.prod (i+2*j+1)
    have v2 := s.prod (i+2*j+2)
    simp only [wt,evenAt,oddAt,minusAt,peak,show i+2*(j+1)=i+2*j+2 by omega]
    by_cases e : u (i+2*j)+u (i+2*j+2)≤u (i+2*j+1)
    · simp only [e,ite_true]
      grind
    simp only [e,ite_false]
    grind
end E612.HalfCore

namespace E612.HalfCore
set_option maxHeartbeats 2200000
set_option linter.unusedVariables false
open scoped Classical

def per (n : Nat) (f : Seq) := ∀ i, f (i+n)=f i
variable {r d t M : Int} {a u b g v : Seq} {i n k : Nat}

theorem periodMul (p : per n u) (i k : Nat) : u (i+n*k)=u i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,p,ih]

theorem around (p : per n v) (i : Nat) : total v i n = total v 0 n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have w := join v i n 1
    simp only [total,p i] at w
    omega

theorem laps (p : per n v) (i k : Nat) :
    total v i (n*k) = k*total v 0 n := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.mul_succ,join,ih,around p (i+n*k),show ((k+1:Nat):Int)=(k:Int)+1 by omega]
    grind

theorem common (u : Seq) (h : ∀ i, 0<u i) (n : Nat) :
    ∃ M : Int, 0<M ∧ ∀ i, i<n → u i ∣ M := by
  induction n with
  | zero => exact ⟨1,by decide,by omega⟩
  | succ n ih =>
    obtain ⟨m,pos,z⟩ := ih
    refine ⟨m*u n,Int.mul_pos pos (h n),?_⟩
    intro i b
    by_cases e : i=n
    · subst i; exact ⟨m,Int.mul_comm _ _⟩
    obtain ⟨q,v⟩ := z i (by omega)
    exact ⟨q*u n, by rw [v,Int.mul_assoc]⟩

theorem denom (p : per n u) (pos : 0<n) (h : ∀ i, 0<u i) (b : Seq) :
    ∃ M : Int, ∃ g : Seq, 0<M ∧ ∀ i, u i*g i=M*b i := by
  obtain ⟨m,y,z⟩ := common u h n
  refine ⟨m,fun i => (m / u i)*b i, y,?_⟩
  intro i
  have e := periodMul p (i%n) (i/n)
  rw [Nat.mod_add_div] at e
  have w := z (i%n) (Nat.mod_lt i pos)
  rw [←e] at w
  rw [← Int.mul_assoc,Int.mul_ediv_cancel' w]

structure Scalar (r d : Int) (n : Nat) (a u : Seq) : Prop where
  hr : 2≤r
  pos : 0<n
  pa : per n a
  pu : per n u
  hu : ∀ i, 0<u i
  triple : ∀ i, a i+a (i+1)+a (i+2)=d+u (i+1)
  pair : ∀ i, a i*u (i+1)+a (i+1)*u i≤2*r*u i*u (i+1)

def bal (r : Int) (a u : Seq) (i : Nat) := a i-r*u i

noncomputable def charge (r : Int) (a u : Seq) (i : Nat) :=
  if r*u (i+1)<a (i+1) ∧ u i+u (i+2)≤u (i+1) then
    bal r a u i+bal r a u (i+1)+bal r a u (i+2)
  else 0

theorem toLine (s : Scalar r d n a u) :
    ∃ M : Int, ∃ g : Seq, Line r d M (fun i => a (i+1)) (fun i => u (i+1))
      (fun i => bal r a u (i+1)) g (fun i => bal r a u (i+1)-charge r a u i) := by
  obtain ⟨M,g,p,eq⟩ := denom s.pu s.pos s.hu (bal r a u)
  refine ⟨M,fun i => g (i+1), s.hr,p,fun _ => s.hu _,fun _ => rfl,
    fun i => s.triple (i+1),fun i => eq (i+1),?_,?_,?_⟩
  · intro i
    have t := s.pair (i+1)
    have v := eq (i+1)
    have w := eq (i+1+1)
    have e := Int.mul_nonneg (Int.le_of_lt p)
      (show 0≤2*r*u (i+1)*u (i+1+1)-
        (a (i+1)*u (i+1+1)+a (i+1+1)*u (i+1)) by omega)
    have v' := congrArg (fun x => x*u (i+1+1)) v
    have w' := congrArg (fun x => x*u (i+1)) w
    by_cases q : 0<g (i+1)+g (i+1+1)
    · have := Int.mul_pos (Int.mul_pos (s.hu (i+1)) (s.hu (i+1+1))) q
      unfold bal at v w v' w'
      grind
    omega
  · intro i h
    unfold charge bal at *
    rw [ite_eq_right (by omega)]
    omega
  · intro i h
    unfold charge bal at *
    have q : r*u (i+1+1)<a (i+1+1) := by omega
    simp only [q,true_and]

theorem calcTotal (s : Scalar r d n a u) (hd : d=t*(3*r-1)) :
    total (bal r a u) 0 n=(3*r-1)*(r*t*n-total a 0 n) := by
  have aux (i : Nat) : total (bal r a u) 0 i=total a 0 i-r*total u 0 i ∧
      total a 0 i+total a 1 i+total a 2 i=(i:Int)*d+total u 1 i := by
    induction i with
    | zero => simp [total]
    | succ i ih =>
      rw [join,join,join,join,join,join,show ((i+1:Nat):Int)=(i:Int)+1 by omega]
      simp only [total,Nat.zero_add,Int.add_zero,bal]
      have h := s.triple i
      rw [show 1+i=i+1 by omega,show 2+i=i+2 by omega]
      grind
  have w := aux n
  rw [around s.pa 1,around s.pa 2,around s.pu 1,hd] at w
  have := congrArg (fun x => r*x) w.2
  grind
end E612.HalfCore

namespace E612.HalfCore
set_option maxHeartbeats 1900000
set_option linter.unusedVariables false
variable {r d t p q x y m : Int} {a u : Seq} {n : Nat}
def Contact (r x y z p q w m : Int) :=
  (m-1)*q<y ∧ y≤m*q ∧ m≤2*r ∧
  y+max 0 (x-(2*r-m)*p)+max 0 (z-(2*r-m)*w)≤m*q
def Checks (r : Int) (a u : Seq) :=
  ∀ j, ∃ m, Contact r (a j) (a (j+1)) (a (j+2)) (u j) (u (j+1)) (u (j+2)) m
theorem pairSmall (hp : 0<p) (ord : p≤q) (size : x≤m*p)
    (joint : x+y-(2*r-m)*q≤m*p) : x*q+y*p≤2*r*p*q := by
  have := Int.mul_nonneg (show 0≤q-p by omega) (show 0≤m*p-x by omega)
  have := Int.mul_nonneg (show 0≤p by omega) (show 0≤m*p-(x+y-(2*r-m)*q) by omega)
  grind

theorem fromChecks (hr : 2≤r) (pos : 0<n)
    (pa : per n a) (pu : per n u) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=d+u (i+1))
    (cc : Checks r a u) : Scalar r d n a u := by
  refine ⟨hr,pos,pa,pu,hu,tr,?_⟩
  intro i
  obtain ⟨j,_,size,_,s⟩ := cc (i+n-1)
  rw [show i+n-1+1=i+n by omega,pa i,pu i] at size
  rw [show i+n-1+1=i+n by omega,show i+n-1+2=i+1+n by omega,pa i,pu i,pa (i+1),pu (i+1)] at s
  obtain ⟨k,_,size',_,s'⟩ := cc i
  by_cases o : u i ≤ u (i+1)
  · exact pairSmall (hu i) o size (by omega)
  have w := pairSmall (r:=r) (y:=a i) (hu (i+1)) (show u (i+1)≤u i by omega) size'
    (by omega)
  grind
end E612.HalfCore
