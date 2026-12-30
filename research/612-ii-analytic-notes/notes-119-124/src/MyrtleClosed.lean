import MyrtleLedger
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

open Harbor
open E612.Cycle
open scoped Classical
variable {a u : Harbor.Seq} {n : Nat}

def closed (r : Int) (a : Harbor.Seq) (i : Nat) :=
  ∀k : Nat, mark 8 r a (i+3*k)

theorem ring (r : Int) (pa : Period n a) (i : Nat) :
    closed r a (i+n)=closed r a i := by
  have m (j : Nat) : mark 8 r a (j+n)=mark 8 r a j := by
    unfold mark;rw [show j+n+1=j+1+n by omega,pa,pa]
  exact propext ⟨fun h k=>by rw [←m,show i+3*k+n=i+n+3*k by omega];exact h k,
    fun h k=>by rw [show i+n+3*k=i+3*k+n by omega,m];exact h k⟩

theorem ringStep (r : Int) (pos : 0<n) (pa : Period n a) (i : Nat) :
    closed r a (i+3)=closed r a i := by
  apply propext
  constructor
  · intro h k
    by_cases v : k=0
    · have b:=h (n-1)
      rw [show i+3+3*(n-1)=i+n+n+n by omega] at b
      have m (j : Nat) : mark 8 r a (j+n)=mark 8 r a j := by
        unfold mark;rw [show j+n+1=j+1+n by omega,pa,pa]
      rw [m,m,m] at b;rw [show i+3*k=i by omega];exact b
    rw [show i+3*k=i+3+3*(k-1) by omega];exact h _
  intro h k
  rw [show i+3+3*k=i+3*(k+1) by omega];exact h _

theorem linear (s : Gate r L x y z R p q w) :
    (9*r+5)*(R-z-(x-L))≤24*cost 8 r p q w := by
  have a:=s.lo;have b:=s.hi;have c:=s.hp;have d:=s.hw
  have g:=rawLevels s;unfold rank at g
  have t : 3*(R-z-(x-L))≤8*(p+q+w-24) := by omega
  have :=Int.mul_le_mul_of_nonneg_left t (show 0≤3*r-1 by have :=s.hr;omega)
  unfold cost;grind

def straight (r A B : Int) : Rat := ((9*r+5: Int):Rat)*((A-B:Int):Rat)/24
noncomputable def adjust (r : Int) (a u : Harbor.Seq) (i : Nat) : Rat :=
  if closed r a i then straight r (a (i+1)) (a i)+value r (a (i+1)) (a i)
  else drift r a u i

theorem adjustPer (r : Int) (pa : Period n a) (pu : Period n u) :
    Period n (adjust r a u) := by
  intro i;unfold adjust
  rw [ring r pa,show i+n+1=i+1+n by omega,pa,pa,periodic r pa pu i]

def loose (r : Int) (a u : Harbor.Seq) (i : Nat) := risky r a u i ∧ ¬closed r a i
def change (r : Int) (a u : Harbor.Seq) (i : Nat) := turn r a u i ∧ ¬closed r a i
noncomputable def earn8 (r : Int) (a u : Harbor.Seq) (i : Nat) : Rat :=
  (r:Rat)*(r-4)/198*flag (change r a u) i-(r:Rat)*flag (loose r a u) i
noncomputable def paid8 (r : Int) (a u : Harbor.Seq) (i : Nat) : Rat :=
  earn8 r a u i+adjust r a u (i+3)-adjust r a u i

theorem same (pos : 0<n) (pa : Period n a) (u : Harbor.Seq) (i : Nat) (v : ¬closed r a i) :
    paid8 r a u i=bonus8 r a u i := by
  unfold paid8 bonus8 earn8 score adjust flag change loose
  simp only [ringStep r pos pa i,v,not_false_eq_true,and_true,↓reduceIte]

theorem applies (hr : 200≤r) (s : Harbor.Word 8 r a u) (pos : 0<n) (pa : Period n a) :
    Valid 8 r a u (value r) (paid8 r a u) := by
  intro i h j
  by_cases v : closed r a i
  · have b:=Rat.intCast_le_intCast.mpr (linear (raw hr s i h j))
    unfold paid8 earn8 adjust flag change loose straight
    simp only [ringStep r pos pa i,v,not_true_eq_false,and_false,↓reduceIte]
    grind
  rw [same pos pa u i v];exact valid hr s i h j

theorem noWaste (hr : 200≤r) (pos : 0<n) (pa : Period n a) (u : Harbor.Seq) (i : Nat) :
    paid8 r a u i≤bonus 8 r a u (value r) (paid8 r a u) i := by
  by_cases b : doubleCut r a i
  · unfold bonus;rw [ite_eq_left b.1,ite_eq_left b.2];exact Rat.le_refl
  have v : ¬closed r a i := fun f=> b ⟨f 0,f 1⟩
  rw [same pos pa u i v]
  have e:=coveredSum hr a u i
  unfold bonus at *
  by_cases h : mark 8 r a i
  · have j : ¬mark 8 r a (i+3) := fun g=>b ⟨h,g⟩
    simp only [h,j,↓reduceIte] at *;exact e
  simp only [h,↓reduceIte] at *;exact e
end E612.Myrtle
